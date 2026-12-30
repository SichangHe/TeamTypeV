// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! This module provides a [`ConnectionManager`], which can be used to connect to other daemons.

use std::collections::{HashMap, HashSet};
use std::fs::{self, File, OpenOptions};
use std::future::IntoFuture;
use std::io::{Read, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::str::FromStr;
use std::time::Duration;

use anyhow::bail;
use anyhow::{Context, Result};
use async_trait::async_trait;
use futures::{StreamExt, stream::FuturesUnordered};
use iroh::address_lookup::DnsAddressLookup;
use iroh::address_lookup::pkarr::{PkarrPublisher, PkarrResolver};
use iroh::endpoint::{
    Connection as IrohEndpointConnection, ConnectionError, RecvStream, RelayMode, RelayStatus,
    SendStream, TransportAddrInfo, presets,
};
use iroh::{Endpoint, EndpointAddr, PublicKey, RelayMap, RelayUrl, SecretKey, Watcher};
use postcard::{from_bytes, to_allocvec};
use tokio::sync::{mpsc, oneshot};
use tokio::task::{AbortHandle, JoinHandle};
use tokio::time::{sleep, timeout};
use tracing::{debug, info, warn};
use url::Url;

use self::links::{
    Attempt, CONNECT_TIMEOUT, ConnId, Effect, Event, Generation, Links, Outcome, Role,
};
use self::sync::{Connection, DocumentGone, PeerMessage, SyncActor};
use crate::config::AppConfig;
use crate::daemon::DocumentActorHandle;
use crate::perf;
use crate::wire::ALPN;

mod links;
#[cfg(test)]
mod links_sim_tests;
pub(crate) mod sync;
mod tunnel;

pub use tunnel::run as run_tunnel;

#[test]
fn forwarding_protocol_rejects_legacy_alpn() {
    assert_ne!(ALPN, b"/teamtype-fork/2".as_slice());
    assert_ne!(ALPN, b"/teamtype-fork/3".as_slice());
    assert_ne!(ALPN, b"/teamtype-fork/4".as_slice());
    assert_ne!(ALPN, b"/teamtype-fork/5".as_slice());
}

const PEER_TIMEOUT: Duration = Duration::from_secs(6);
const RECONNECT_TIMEOUT: Duration = Duration::from_secs(2);
const RETRY_CONNECT_TIMEOUT: Duration = Duration::from_secs(8);
/// The error code with which a daemon closes a connection it refuses as a duplicate.
const DUPLICATE_CLOSE_CODE: u32 = 1;
const ENDPOINT_CLOSE_TIMEOUT: Duration = Duration::from_secs(2);

#[derive(Clone)]
struct SecretAddress {
    endpoint_addr: EndpointAddr,
    passphrase: SecretKey,
}

impl SecretAddress {
    /// Without the peer's last direct addresses if it `moved`, and for every third attempt.
    fn reconnect_addr(&self, previous_attempts: usize, moved: bool) -> EndpointAddr {
        if moved || (previous_attempts > 0 && previous_attempts.is_multiple_of(3)) {
            EndpointAddr::from_parts(
                self.endpoint_addr.id,
                self.endpoint_addr
                    .addrs
                    .iter()
                    .filter(|addr| addr.is_relay())
                    .cloned(),
            )
        } else {
            self.endpoint_addr.clone()
        }
    }
}

impl FromStr for SecretAddress {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self> {
        let parts: Vec<&str> = s.split('#').collect();
        if parts.len() != 2 {
            bail!("Peer string must have format <endpoint_id>#<passphrase>");
        }

        let endpoint_addr = PublicKey::from_str(parts[0])?.into();
        let passphrase = SecretKey::from_str(parts[1])?;

        Ok(Self {
            endpoint_addr,
            passphrase,
        })
    }
}

enum PeerAuth {
    MyPassphrase(SecretKey),
    YourPassphrase(SecretKey),
}

pub struct ConnectionManager {
    message_tx: mpsc::Sender<EndpointMessage>,
    secret_address: String,
}

impl ConnectionManager {
    pub async fn new(
        app_config: &AppConfig,
        document_handle: DocumentActorHandle,
        base_dir: &Path,
    ) -> Result<Self> {
        let (message_tx, message_rx) = mpsc::channel(1);

        let (endpoint, my_passphrase) = Self::build_endpoint(app_config, base_dir).await?;

        let encoded_passphrase = data_encoding::HEXLOWER.encode(&my_passphrase.to_bytes());
        let secret_address = format!("{}#{}", endpoint.id(), encoded_passphrase);

        let mut actor = EndpointActor::new(
            endpoint,
            message_rx,
            message_tx.clone(),
            document_handle,
            my_passphrase,
            app_config.clone(),
        );
        actor.forward_port = app_config.forward_port;

        tokio::spawn(async move { actor.run().await });

        Ok(Self {
            message_tx,
            secret_address,
        })
    }

    #[must_use]
    pub fn secret_address(&self) -> &str {
        &self.secret_address
    }

    pub async fn connect(&self, secret_address: String) -> Result<()> {
        let (response_tx, response_rx) = oneshot::channel();

        self.message_tx
            .send(EndpointMessage::Connect {
                secret_address: SecretAddress::from_str(&secret_address)?,
                response_tx: Some(response_tx),
                previous_attempts: 0,
                generation: None,
            })
            .await
            .map_err(|_| anyhow::anyhow!("The connection manager has stopped"))?;

        response_rx.await??;

        Ok(())
    }

    async fn build_endpoint(
        app_config: &AppConfig,
        base_dir: &Path,
    ) -> Result<(Endpoint, SecretKey)> {
        if !app_config.is_host() {
            Self::forget_copied_key(base_dir);
        }
        let (secret_key, my_passphrase) = Self::get_keypair(base_dir);
        Ok((
            Self::bind_endpoint(app_config, secret_key).await?,
            my_passphrase,
        ))
    }

    /// Binds an endpoint without reading or changing the daemon's identity on disk.
    async fn bind_endpoint(app_config: &AppConfig, secret_key: SecretKey) -> Result<Endpoint> {
        let mut builder = Endpoint::builder(presets::N0)
            .secret_key(secret_key)
            .alpns(vec![ALPN.to_vec(), tunnel::ALPN.to_vec()])
            .transport_config(
                iroh::endpoint::QuicTransportConfig::builder()
                    .enable_segmentation_offload(false)
                    .build(),
            );

        let relay_mode = match &app_config.iroh_relay {
            Some(iroh_relay) => {
                let relay_url = RelayUrl::from_str(iroh_relay)?;
                let relay_map = RelayMap::from(relay_url);
                RelayMode::Custom(relay_map)
            }
            _ => RelayMode::Default,
        };
        builder = builder.relay_mode(relay_mode);

        let iroh_dns_lookup = app_config.iroh_dns_domain.as_ref().map_or_else(
            DnsAddressLookup::n0_dns,
            |iroh_dns_domain| {
                let iroh_dns_domain_clone = iroh_dns_domain.clone();
                DnsAddressLookup::builder(iroh_dns_domain_clone)
            },
        );
        builder = builder.address_lookup(iroh_dns_lookup);

        // Peers are also looked up at the server itself, over HTTPS. A joiner who asks the DNS
        // before the sharer's address is published (about 4 s after its start) gets "no such
        // name", which the network's DNS server then repeats for minutes: the join failed.
        let (publisher, resolver) = match &app_config.iroh_pkarr_relay {
            Some(iroh_pkarr_relay) => {
                let url = Url::parse(iroh_pkarr_relay)?;
                (
                    PkarrPublisher::builder(url.clone()),
                    PkarrResolver::builder(url),
                )
            }
            _ => (PkarrPublisher::n0_dns(), PkarrResolver::n0_dns()),
        };
        builder = builder.address_lookup(publisher).address_lookup(resolver);

        Ok(builder.bind().await?)
    }

    /// A joiner whose `.teamtypev` was copied from another directory would share that directory's
    /// identity, and the two would keep replacing each other's connection. So a joiner's key is
    /// tied to its directory, and a copied one is replaced.
    fn forget_copied_key(base_dir: &Path) {
        let teamtypev_dir = base_dir.join(".teamtypev");
        let key_dir_file = teamtypev_dir.join("key-dir");
        let this_dir = fs::canonicalize(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
        let this_dir = this_dir.display().to_string();
        let key_dir = fs::read_to_string(&key_dir_file).ok();
        if key_dir.as_deref() != Some(this_dir.as_str()) {
            if teamtypev_dir.join("key").exists() {
                info!("This directory's .teamtypev/key was made elsewhere; making a new one.");
                let _ = fs::remove_file(teamtypev_dir.join("key"));
            }
            if let Err(err) = fs::write(&key_dir_file, &this_dir) {
                warn!("Failed to write {}: {err}", key_dir_file.display());
            }
        }
    }

    fn get_keypair(base_dir: &Path) -> (SecretKey, SecretKey) {
        let keyfile = base_dir.join(".teamtypev").join("key");
        if keyfile.exists() {
            let metadata =
                fs::metadata(&keyfile).expect("Expected to have access to metadata of the keyfile");

            let current_permissions = metadata.permissions().mode();
            let allowed_permissions = 0o100_600;
            assert!(
                current_permissions == allowed_permissions,
                "For security reasons, please make sure to set the key file to user-readable only (set the permissions to 600)."
            );

            assert!(
                metadata.len() == 64,
                "Your keyfile is not 64 bytes long. This is a sign that it was created by a TeamTypeV version older than 0.7.0, which is not compatible. Please remove .teamtypev/key, and try again."
            );

            debug!("Re-using existing keypair.");
            let mut file = File::open(keyfile).expect("Failed to open key file");

            let mut secret_key = [0; 32];
            file.read_exact(&mut secret_key)
                .expect("Failed to read from key file");

            let mut passphrase = [0; 32];
            file.read_exact(&mut passphrase)
                .expect("Failed to read from key file");

            (
                SecretKey::from_bytes(&secret_key),
                SecretKey::from_bytes(&passphrase),
            )
        } else {
            debug!("Generating new keypair.");
            let secret_key = SecretKey::generate();
            let passphrase = SecretKey::generate();

            let mut file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(keyfile)
                .expect("Should have been able to create key file that did not exist before");

            file.write_all(&secret_key.to_bytes())
                .expect("Failed to write to key file");
            file.write_all(&passphrase.to_bytes())
                .expect("Failed to write to key file");

            (secret_key, passphrase)
        }
    }
}

enum EndpointMessage {
    // Instruct the endpoint to connect to a new peer.
    Connect {
        // All information we need to connect to another peer.
        secret_address: SecretAddress,
        // On connection success, this channel will be pinged.
        // Used for the initial connection, where we want to fail if connecting fails.
        response_tx: Option<oneshot::Sender<Result<()>>>,
        // How many times have we already attempted to connect?
        previous_attempts: usize,
        // Reconnects from an older connection must not replace a newer one.
        generation: Option<Generation>,
    },
    /// The next attempt of the reconnect loop of `generation`.
    Redial {
        peer: PublicKey,
        previous_attempts: usize,
        generation: Generation,
    },
    Connected {
        peer: PublicKey,
        response_tx: Option<oneshot::Sender<Result<()>>>,
        previous_attempts: usize,
        generation: Generation,
        result: Result<IrohEndpointConnection>,
    },
    /// The sync task of `conn` ended or was aborted.
    SyncEnded {
        peer: PublicKey,
        conn: ConnId,
        outcome: Outcome,
    },
    /// Test hook: whether a sync task for `peer_id` is running.
    #[cfg(test)]
    Live {
        peer_id: PublicKey,
        response_tx: oneshot::Sender<bool>,
    },
}

/// What the effects of one event may use: the message's own data.
#[derive(Default)]
struct Origin {
    response_tx: Option<oneshot::Sender<Result<()>>>,
    err: Option<anyhow::Error>,
    /// New connections that no effect has claimed yet.
    conns: HashMap<ConnId, IrohEndpointConnection>,
}

impl Origin {
    fn warn_if_protocol_mismatch(&self) {
        if let Some(err) = &self.err
            && format!("{err:#}").contains("known protocol")
        {
            warn!(
                "The peer runs a teamtypev version that cannot sync with yours; install the same build on both sides."
            );
        }
    }
}

/// Whether somebody else answered at the address of the peer: the handshake, which proves the
/// peer's identity, was refused. After a daemon ends, another one on its computer may get its port.
fn answered_by_another(err: &anyhow::Error) -> bool {
    err.chain().any(|cause| {
        matches!(
            cause.downcast_ref::<ConnectionError>(),
            Some(ConnectionError::TransportError(_) | ConnectionError::ConnectionClosed(_))
        )
    }) && !format!("{err:#}").contains("known protocol")
}

struct SyncTask {
    peer: PublicKey,
    abort: AbortHandle,
}

// Owns the Iroh endpoint, accepts incoming connections, and can be instructed to connect to
// another daemon. All decisions about connections are made by `links`; this performs them.
struct EndpointActor {
    endpoint: Endpoint,
    app_config: AppConfig,
    message_rx: mpsc::Receiver<EndpointMessage>,
    message_tx: mpsc::Sender<EndpointMessage>,
    document_handle: DocumentActorHandle,
    my_passphrase: SecretKey,
    links: Links,
    /// The sync task of each connection.
    tasks: HashMap<ConnId, SyncTask>,
    /// The address each peer we were told to connect to was given, updated with what we learn.
    dial_addresses: HashMap<PublicKey, SecretAddress>,
    /// Peers at whose known addresses somebody else answered.
    moved: HashSet<PublicKey>,
    next_conn: u64,
    forward_port: Option<u16>,
    started: tokio::time::Instant,
}

impl EndpointActor {
    fn new(
        endpoint: Endpoint,
        message_rx: mpsc::Receiver<EndpointMessage>,
        message_tx: mpsc::Sender<EndpointMessage>,
        document_handle: DocumentActorHandle,
        my_passphrase: SecretKey,
        app_config: AppConfig,
    ) -> Self {
        Self {
            links: Links::new(endpoint.id(), Duration::ZERO),
            endpoint,
            app_config,
            message_rx,
            message_tx,
            document_handle,
            my_passphrase,
            tasks: HashMap::new(),
            dial_addresses: HashMap::new(),
            moved: HashSet::new(),
            next_conn: 0,
            forward_port: None,
            started: tokio::time::Instant::now(),
        }
    }

    fn new_conn_id(&mut self) -> ConnId {
        self.next_conn += 1;
        ConnId(self.next_conn)
    }

    /// Gives `event` to `links` and performs the effects.
    async fn apply(&mut self, event: Event, mut origin: Origin) {
        for effect in self.links.step(self.started.elapsed(), event) {
            self.perform(effect, &mut origin).await;
        }
    }

    async fn handle_message(&mut self, message: EndpointMessage) {
        match message {
            EndpointMessage::Connect {
                secret_address,
                response_tx,
                previous_attempts,
                generation,
            } => {
                let peer = secret_address.endpoint_addr.id;
                if generation.is_none() {
                    self.dial_addresses
                        .entry(peer)
                        .or_insert_with(|| secret_address.clone());
                }
                let event = Event::Connect {
                    peer,
                    previous_attempts,
                    generation,
                    initial: response_tx.is_some(),
                };
                let origin = Origin {
                    response_tx,
                    ..Origin::default()
                };
                self.apply(event, origin).await;
            }
            EndpointMessage::Redial {
                peer,
                previous_attempts,
                generation,
            } => {
                let event = Event::Connect {
                    peer,
                    previous_attempts,
                    generation: Some(generation),
                    initial: false,
                };
                self.apply(event, Origin::default()).await;
            }
            EndpointMessage::Connected {
                peer,
                response_tx,
                previous_attempts,
                generation,
                result,
            } => {
                let id = self.new_conn_id();
                let mut origin = Origin {
                    response_tx,
                    ..Origin::default()
                };
                let conn = match result {
                    Ok(conn) => {
                        origin.conns.insert(id, conn);
                        Some(id)
                    }
                    Err(err) => {
                        debug!("Dialing peer {} failed: {err:#}", peer.fmt_short());
                        if answered_by_another(&err) {
                            self.moved.insert(peer);
                        }
                        origin.err = Some(err);
                        None
                    }
                };
                let event = Event::DialDone {
                    attempt: Attempt {
                        peer,
                        previous_attempts,
                        generation,
                        initial: origin.response_tx.is_some(),
                    },
                    conn,
                };
                self.apply(event, origin).await;
            }
            EndpointMessage::SyncEnded {
                peer,
                conn,
                outcome,
            } => {
                self.tasks.remove(&conn);
                let event = Event::SyncEnded {
                    peer,
                    conn,
                    outcome,
                };
                self.apply(event, Origin::default()).await;
            }
            #[cfg(test)]
            EndpointMessage::Live {
                peer_id,
                response_tx,
            } => {
                let _ = response_tx.send(self.links.is_live(peer_id));
            }
        }
    }

    async fn perform(&mut self, effect: Effect, origin: &mut Origin) {
        match effect {
            Effect::Dial {
                peer,
                previous_attempts,
                generation,
                initial,
                reset_dns,
            } => {
                if reset_dns && let Ok(resolver) = self.endpoint.dns_resolver() {
                    resolver.reset();
                }
                let moved = self.moved.remove(&peer);
                if moved && self.tasks.is_empty() {
                    // The endpoint tries every address it knows, for as long as it is asked to,
                    // and whoever answers first decides. Only a new one forgets them.
                    self.refresh_endpoint().await;
                }
                let response_tx = origin.response_tx.take();
                let message_tx = self.message_tx.clone();
                let Some(secret_address) = self.dial_addresses.get(&peer) else {
                    // Cannot happen: a peer is dialed only after its address was given. If it
                    // did, the machine hears of a failed dial and recovers.
                    let result = Err(anyhow::anyhow!("No address is known for the peer"));
                    tokio::spawn(async move {
                        let _ = message_tx
                            .send(EndpointMessage::Connected {
                                peer,
                                response_tx,
                                previous_attempts,
                                generation,
                                result,
                            })
                            .await;
                    });
                    return;
                };
                let endpoint_addr = secret_address.reconnect_addr(previous_attempts, moved);
                let connect_timeout = if initial {
                    CONNECT_TIMEOUT
                } else {
                    RETRY_CONNECT_TIMEOUT
                };
                let endpoint = self.endpoint.clone();
                tokio::spawn(async move {
                    let timer = perf::timer("peer.dial");
                    let result = timeout(connect_timeout, endpoint.connect(endpoint_addr, ALPN))
                        .await
                        .map_err(anyhow::Error::from)
                        .and_then(|result| result.map_err(anyhow::Error::from));
                    timer.done(&[
                        ("attempt", previous_attempts as u64 + 1),
                        ("ok", u64::from(result.is_ok())),
                    ]);
                    let _ = message_tx
                        .send(EndpointMessage::Connected {
                            peer,
                            response_tx,
                            previous_attempts,
                            generation,
                            result,
                        })
                        .await;
                });
            }
            Effect::Retry {
                peer,
                previous_attempts,
                generation,
                after,
            } => {
                origin.warn_if_protocol_mismatch();
                let message_tx = self.message_tx.clone();
                tokio::spawn(async move {
                    sleep(after).await;
                    debug!(
                        "Making another attempt to connect to peer {}...",
                        peer.fmt_short()
                    );
                    let _ = message_tx
                        .send(EndpointMessage::Redial {
                            peer,
                            previous_attempts,
                            generation,
                        })
                        .await;
                });
            }
            Effect::StartSync {
                peer, conn, role, ..
            } => {
                let Some(iroh_conn) = origin.conns.remove(&conn) else {
                    self.report_ended(peer, conn, Outcome::Crashed);
                    return;
                };
                let auth = match role {
                    Role::Dialer => {
                        info!(
                            "Connected to peer {}. Open files from this directory in your editor. TeamTypeV keeps syncing while it runs; press Ctrl+C to stop.",
                            iroh_conn.remote_id().fmt_short()
                        );
                        let remote = self.endpoint.remote_info(peer).await;
                        let Some(address) = self.dial_addresses.get_mut(&peer) else {
                            iroh_conn.close(0u32.into(), b"no passphrase");
                            self.report_ended(peer, conn, Outcome::Crashed);
                            return;
                        };
                        if let Some(remote) = remote {
                            let addrs: Vec<_> = remote
                                .into_addrs()
                                .map(TransportAddrInfo::into_addr)
                                .collect();
                            let direct = addrs.iter().filter(|addr| addr.is_ip()).count() as u64;
                            perf::event(
                                "peer.addresses",
                                &[("direct", direct), ("relay", addrs.len() as u64 - direct)],
                            );
                            address.endpoint_addr = EndpointAddr::from_parts(peer, addrs);
                        }
                        PeerAuth::YourPassphrase(address.passphrase.clone())
                    }
                    Role::Acceptor => {
                        info!("Someone connected: peer {}.", peer.fmt_short());
                        PeerAuth::MyPassphrase(self.my_passphrase.clone())
                    }
                };
                let document_handle = self.document_handle.clone();
                let message_tx = self.message_tx.clone();
                // Whatever ends the task, even a panic, `links` hears about it once.
                let task = tokio::spawn(async move {
                    let (outcome, result) =
                        Self::handle_peer(document_handle, iroh_conn, auth).await;
                    if let Err(err) = result {
                        if err.is::<DocumentGone>() {
                            debug!(
                                "The document stopped; ending the sync with peer {}.",
                                peer.fmt_short()
                            );
                        } else {
                            match role {
                                Role::Dialer => debug!("Error while handling a peer: {err:?}"),
                                Role::Acceptor => warn!("Incoming connection failed: {err}"),
                            }
                        }
                    }
                    if role == Role::Acceptor {
                        info!("Peer {} disconnected.", peer.fmt_short());
                    }
                    outcome
                });
                let abort = task.abort_handle();
                tokio::spawn(async move {
                    let outcome = task.await.unwrap_or(Outcome::Crashed);
                    let _ = message_tx
                        .send(EndpointMessage::SyncEnded {
                            peer,
                            conn,
                            outcome,
                        })
                        .await;
                });
                self.tasks.insert(conn, SyncTask { peer, abort });
            }
            Effect::AbortSync { conn } => {
                if let Some(task) = self.tasks.remove(&conn) {
                    task.abort.abort();
                    debug!("Replaced an existing connection to peer {}.", task.peer);
                }
            }
            Effect::Close { conn } => {
                if let Some(conn) = origin.conns.remove(&conn) {
                    debug!(
                        "Refusing or dropping a duplicate connection from {}.",
                        conn.remote_id()
                    );
                    conn.close(DUPLICATE_CLOSE_CODE.into(), b"duplicate connection");
                }
            }
            Effect::Answer { ok } => {
                if !ok {
                    origin.warn_if_protocol_mismatch();
                }
                if let Some(response_tx) = origin.response_tx.take() {
                    // The caller may have given up already.
                    let _ = response_tx.send(if ok {
                        Ok(())
                    } else {
                        Err(origin
                            .err
                            .take()
                            .unwrap_or_else(|| anyhow::anyhow!("Connecting failed")))
                    });
                }
            }
            Effect::ResetDns => {
                debug!("Network returned; refreshing disconnected relay state.");
                if let Ok(resolver) = self.endpoint.dns_resolver() {
                    resolver.reset();
                }
            }
            Effect::RefreshEndpoint => self.refresh_endpoint().await,
            Effect::Lost { peer } => info!(
                "Connection to peer {} lost, will keep trying to reconnect...",
                peer.fmt_short()
            ),
            Effect::WarnSharedKey => warn!(
                "The connection dropped 10 times in a minute. Another teamtypev process probably uses this directory's .teamtypev/key, for example in a copied .teamtypev directory, and keeps replacing this connection; delete .teamtypev/key in the copy."
            ),
            Effect::WarnFlapping { peer } => warn!(
                "Peer {peer} connected 10 times in a minute. Two teamtypev processes probably use the same .teamtypev/key, for example in a copied .teamtypev directory, and keep replacing each other; delete .teamtypev/key in all but one."
            ),
        }
    }

    /// Replaces the endpoint by a new one with the same identity.
    async fn refresh_endpoint(&mut self) {
        match ConnectionManager::bind_endpoint(&self.app_config, self.endpoint.secret_key().clone())
            .await
        {
            Ok(endpoint) => {
                debug!("Replacing the disconnected endpoint.");
                let previous_endpoint = std::mem::replace(&mut self.endpoint, endpoint);
                let _ = timeout(ENDPOINT_CLOSE_TIMEOUT, previous_endpoint.close()).await;
            }
            Err(err) => warn!("Could not refresh the disconnected endpoint: {err:#}"),
        }
    }

    /// Tells `links` that the sync of `conn` ended without ever running.
    fn report_ended(&self, peer: PublicKey, conn: ConnId, outcome: Outcome) {
        let message_tx = self.message_tx.clone();
        tokio::spawn(async move {
            let _ = message_tx
                .send(EndpointMessage::SyncEnded {
                    peer,
                    conn,
                    outcome,
                })
                .await;
        });
    }

    /// A connection that broke comes back by itself, however long it was up.
    /// Clears relay backoff while disconnected, including at the sharer. Handshakes run
    /// concurrently so a stalled incoming connection cannot delay the relay check.
    async fn run(&mut self) {
        let network_monitor = match netwatch::netmon::Monitor::new().await {
            Ok(monitor) => Some(monitor),
            Err(err) => {
                warn!("Could not monitor network availability: {err}");
                None
            }
        };
        let mut relay_check = tokio::time::interval(RECONNECT_TIMEOUT);
        relay_check.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
        let mut incoming_connections = FuturesUnordered::new();
        let mut tunnel_tasks = Vec::new();
        loop {
            tokio::select! {
                biased;
                _ = relay_check.tick() => {
                    let network_up = network_monitor.as_ref().is_none_or(|monitor| {
                        let state = monitor.interface_state().get();
                        state.have_v4 || state.have_v6
                    });
                    tunnel_tasks.retain(|task: &JoinHandle<()>| !task.is_finished());
                    let tick = Event::Tick {
                        network_up,
                        relay_connected: self
                            .endpoint
                            .home_relay_status()
                            .get()
                            .iter()
                            .any(RelayStatus::is_connected),
                        tunnels_live: !tunnel_tasks.is_empty(),
                        handshakes_pending: !incoming_connections.is_empty(),
                    };
                    self.apply(tick, Origin::default()).await;
                }
                maybe_incoming = self.endpoint.accept() => {
                    match maybe_incoming {
                        Some(incoming) => {
                            incoming_connections.push(timeout(CONNECT_TIMEOUT, incoming.into_future()));
                        }
                        None => {
                            // Endpoint was closed. Let's shut down.
                            break
                        }
                    }
                }
                Some(result) = incoming_connections.next() => {
                    match result {
                        Ok(Ok(conn)) => {
                            if conn.alpn() == tunnel::ALPN {
                                if let Some(port) = self.forward_port {
                                    debug!("Tunnel connected: {}", conn.remote_id());
                                    tunnel_tasks.push(tokio::spawn(tunnel::serve(conn, self.my_passphrase.clone(), port)));
                                }
                            } else {
                                self.handle_incoming_connection(conn).await;
                            }
                        }
                        Ok(Err(err)) => debug!("Error while accepting peer connection: {err}"),
                        Err(err) => debug!("Error while accepting peer connection: {err}"),
                    }
                }
                maybe_message = self.message_rx.recv() => {
                    match maybe_message {
                        Some(message) => self.handle_message(message).await,
                        None => {
                            // Our message channel was closed? Let's shut down.
                            break
                        }
                    }
                }
            }
        }
    }

    async fn handle_incoming_connection(&mut self, conn: IrohEndpointConnection) {
        let peer = conn.remote_id();
        let id = self.new_conn_id();
        let mut origin = Origin::default();
        origin.conns.insert(id, conn);
        self.apply(Event::Incoming { peer, conn: id }, origin).await;
    }

    /// Runs the sync over `conn` until it ends, and says how it ended.
    async fn handle_peer(
        document_handle: DocumentActorHandle,
        conn: IrohEndpointConnection,
        auth: PeerAuth,
    ) -> (Outcome, Result<()>) {
        let mut handshake_done = false;
        let dialed = matches!(auth, PeerAuth::YourPassphrase(_));
        let result = async {
            let timer = perf::timer("peer.handshake");
            let stream =
                timeout(PEER_TIMEOUT, PeerMessageStream::new(conn.clone(), auth)).await??;
            timer.done(&[]);
            handshake_done = true;
            let syncer = SyncActor::new(document_handle, Box::new(stream), dialed);
            syncer.run().await
        }
        .await;
        let refused = matches!(
            conn.close_reason(),
            Some(ConnectionError::ApplicationClosed(close))
                if close.error_code == DUPLICATE_CLOSE_CODE.into()
        );
        conn.close(0u32.into(), b"peer sync ended");
        let outcome = if refused {
            Outcome::Refused
        } else if handshake_done {
            Outcome::Synced
        } else {
            Outcome::NoHandshake
        };
        (outcome, result)
    }
}

// Sends/receives PeerMessages through an Iroh connection.
struct PeerMessageStream {
    message_tx: mpsc::Sender<PeerMessage>,
    message_rx: mpsc::Receiver<Result<PeerMessage>>,
    read_task: JoinHandle<()>,
    write_task: JoinHandle<()>,
}

impl Drop for PeerMessageStream {
    fn drop(&mut self) {
        self.read_task.abort();
        self.write_task.abort();
    }
}

impl PeerMessageStream {
    async fn new(conn: IrohEndpointConnection, auth: PeerAuth) -> Result<Self> {
        let (send, receive) = match auth {
            PeerAuth::YourPassphrase(passphrase) => {
                let (mut send, recv) = conn.open_bi().await?;

                send.write_all(&passphrase.to_bytes()).await?;

                (send, recv)
            }
            PeerAuth::MyPassphrase(passphrase) => {
                let (send, mut recv) = conn.accept_bi().await?;

                let mut received_passphrase = [0; 32];
                recv.read_exact(&mut received_passphrase).await?;

                // Guard against timing attacks.
                if !constant_time_eq::constant_time_eq(&received_passphrase, &passphrase.to_bytes())
                {
                    bail!("Peer provided incorrect passphrase.");
                }

                (send, recv)
            }
        };

        let (message_tx, message_rx) = mpsc::channel(1);
        let read_conn = conn.clone();
        let read_task = tokio::spawn(async move {
            let _ = Self::read_loop(receive, message_tx, read_conn).await;
        });
        let (message_tx, write_rx) = mpsc::channel(1);
        let write_task = tokio::spawn(async move {
            if let Err(err) = Self::write_loop(send, write_rx).await {
                debug!("Peer writer failed: {err}");
                conn.close(0u32.into(), b"peer writer ended");
            }
        });

        Ok(Self {
            message_tx,
            message_rx,
            read_task,
            write_task,
        })
    }

    async fn read_loop(
        mut receive: RecvStream,
        message_tx: mpsc::Sender<Result<PeerMessage>>,
        conn: IrohEndpointConnection,
    ) -> Result<()> {
        loop {
            let result = Self::read_next(&mut receive).await;
            let failed = result.is_err();
            if failed {
                conn.close(0u32.into(), b"peer reader ended");
            }
            message_tx.send(result).await?;
            if failed {
                return Ok(());
            }
        }
    }

    async fn read_next(receive: &mut RecvStream) -> Result<PeerMessage> {
        const CHUNK: usize = 1 << 20;
        let mut message_len_buf = [0; 4];
        Self::read_exact(receive, &mut message_len_buf).await?;
        let byte_count = u32::from_be_bytes(message_len_buf);

        // Grow with the bytes that arrive: the length is the peer's claim, and must not make us
        // allocate gigabytes up front.
        let mut bytes = Vec::new();
        let mut remaining = byte_count as usize;
        while remaining > 0 {
            let start = bytes.len();
            let take = remaining.min(CHUNK);
            bytes.resize(start + take, 0);
            Self::read_exact(receive, &mut bytes[start..]).await?;
            remaining -= take;
        }
        from_bytes(&bytes).context("Could not read the peer's message; the peer probably runs a different teamtypev version")
    }

    /// Times out only when bytes stop arriving, allowing large sync messages to make progress.
    async fn read_exact(receive: &mut RecvStream, mut bytes: &mut [u8]) -> Result<()> {
        while !bytes.is_empty() {
            let count = timeout(PEER_TIMEOUT, receive.read(bytes))
                .await??
                .context("Peer stream ended")?;
            bytes = &mut bytes[count..];
        }
        Ok(())
    }

    /// Writes independently of document processing. Flow control may pause a write indefinitely;
    /// only the reader's time spent waiting for bytes determines peer inactivity.
    async fn write_loop(
        mut send: SendStream,
        mut message_rx: mpsc::Receiver<PeerMessage>,
    ) -> Result<()> {
        loop {
            let message = match timeout(Duration::from_secs(2), message_rx.recv()).await {
                Ok(Some(message)) => message,
                Ok(None) => return Ok(()),
                Err(_) => PeerMessage::Heartbeat,
            };
            let bytes = to_allocvec(&message).context("Failed to convert PeerMessage to bytes")?;
            let byte_count = u32::try_from(bytes.len())?;
            send.write_all(&byte_count.to_be_bytes()).await?;
            send.write_all(&bytes).await?;
        }
    }
}

#[async_trait]
impl Connection<PeerMessage> for PeerMessageStream {
    async fn send(&mut self, message: PeerMessage) -> Result<()> {
        self.message_tx
            .send(message)
            .await
            .context("Peer writer ended")
    }

    async fn next(&mut self) -> Result<PeerMessage> {
        self.message_rx
            .recv()
            .await
            .context("Failed to await next peer message")?
    }
}

#[cfg(test)]
mod recovery_tests {
    use super::*;

    #[test]
    fn rediscovery_keeps_relay_hint() -> Result<()> {
        let relay: RelayUrl = "https://relay.example.com".parse()?;
        let address = SecretAddress {
            endpoint_addr: EndpointAddr::new(SecretKey::generate().public())
                .with_relay_url(relay.clone())
                .with_ip_addr("127.0.0.1:1234".parse()?),
            passphrase: SecretKey::generate(),
        };
        assert_eq!(address.reconnect_addr(2, false), address.endpoint_addr);
        let fresh = address.reconnect_addr(3, false);
        assert_eq!(address.reconnect_addr(1, true), fresh);
        assert_eq!(fresh.relay_urls().collect::<Vec<_>>(), vec![&relay]);
        assert_eq!(fresh.ip_addrs().count(), 0);
        Ok(())
    }

    #[tokio::test]
    async fn tunnel_survives_blocked_relay_without_sync_peers() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::create_dir(dir.path().join(".teamtypev"))?;
        let config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            iroh_relay: Some("http://127.0.0.1:9".to_owned()),
            ..AppConfig::default()
        };
        let endpoint = ConnectionManager::bind_endpoint(&config, SecretKey::generate()).await?;
        let address = endpoint.addr();
        let client = Endpoint::builder(presets::Minimal).bind().await?;
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
        let port = listener.local_addr()?.port();
        let echo = tokio::spawn(async move {
            let (mut tcp, _) = listener.accept().await?;
            let (mut read, mut write) = tcp.split();
            tokio::io::copy(&mut read, &mut write).await
        });
        let passphrase = SecretKey::generate();
        let (tx, rx) = mpsc::channel(1);
        let doc = DocumentActorHandle::new(&config, true, true).expect("starts");
        let mut actor =
            EndpointActor::new(endpoint.clone(), rx, tx, doc, passphrase.clone(), config);
        actor.forward_port = Some(port);
        actor.links.seed_generation(client.id(), 1);
        let task = tokio::spawn(async move { actor.run().await });
        let conn = timeout(CONNECT_TIMEOUT, client.connect(address, tunnel::ALPN)).await??;
        let (mut send, mut recv) = conn.open_bi().await?;
        send.write_all(&passphrase.to_bytes()).await?;
        send.write_all(b"before").await?;
        let mut bytes = [0; 6];
        timeout(PEER_TIMEOUT, recv.read_exact(&mut bytes)).await??;
        assert_eq!(&bytes, b"before");
        sleep(CONNECT_TIMEOUT + RECONNECT_TIMEOUT).await;
        assert!(!endpoint.is_closed());
        assert!(
            endpoint
                .home_relay_status()
                .get()
                .iter()
                .all(|relay| !relay.is_connected())
        );
        send.write_all(b"after!").await?;
        timeout(PEER_TIMEOUT, recv.read_exact(&mut bytes)).await??;
        assert_eq!(&bytes, b"after!");
        conn.close(0u32.into(), b"test finished");
        task.abort();
        echo.abort();
        let _ = timeout(ENDPOINT_CLOSE_TIMEOUT, endpoint.close()).await;
        let _ = timeout(ENDPOINT_CLOSE_TIMEOUT, client.close()).await;
        Ok(())
    }

    #[tokio::test]
    async fn slow_connect_finishes_within_deadline() -> Result<()> {
        let server = Endpoint::builder(presets::Minimal)
            .alpns(vec![ALPN.to_vec()])
            .bind()
            .await?;
        let client = Endpoint::builder(presets::Minimal).bind().await?;
        let address = server.addr();
        let accept = tokio::spawn(async move {
            sleep(Duration::from_secs(5)).await;
            let incoming = server.accept().await.context("server closed")?;
            let conn = incoming.await?;
            conn.closed().await;
            server.close().await;
            Ok::<_, anyhow::Error>(())
        });
        let conn = timeout(RETRY_CONNECT_TIMEOUT, client.connect(address, ALPN)).await??;
        conn.close(0u32.into(), b"test finished");
        timeout(ENDPOINT_CLOSE_TIMEOUT, client.close()).await?;
        timeout(CONNECT_TIMEOUT, accept).await???;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn failed_initial_connection_leaves_retry_to_caller() -> Result<()> {
        let endpoint = Endpoint::builder(presets::Minimal).bind().await?;
        let peer_id = SecretKey::generate().public();
        let directory = tempfile::tempdir()?;
        fs::create_dir(directory.path().join(".teamtypev"))?;
        let config = AppConfig {
            base_dir: directory.path().into(),
            ..AppConfig::default()
        };
        let document_handle = DocumentActorHandle::new(&config, false, false).expect("starts");
        let (message_tx, message_rx) = mpsc::channel(1);
        let passphrase = SecretKey::from_bytes(&[42; 32]);
        let mut actor = EndpointActor::new(
            endpoint,
            message_rx,
            message_tx,
            document_handle,
            passphrase.clone(),
            config,
        );
        actor.links.seed_generation(peer_id, 1);
        let (response_tx, response_rx) = oneshot::channel();
        actor
            .handle_message(EndpointMessage::Connected {
                peer: peer_id,
                response_tx: Some(response_tx),
                previous_attempts: 0,
                generation: Generation(1),
                result: Err(anyhow::anyhow!("Initial connection failed")),
            })
            .await;
        assert!(response_rx.await?.is_err());
        assert!(
            timeout(Duration::from_millis(100), actor.message_rx.recv())
                .await
                .is_err(),
            "Caller retry must not compete with a background reconnect"
        );
        actor.endpoint.close().await;
        Ok(())
    }

    /// The peer's daemon ended and another one got its port. The endpoint keeps knocking there,
    /// also with the right address next to it; a new endpoint with the new address connects.
    #[tokio::test]
    async fn another_daemon_at_the_peers_old_address_is_noticed() -> Result<()> {
        let bind = || async {
            Ok::<_, anyhow::Error>(
                Endpoint::builder(presets::Minimal)
                    .alpns(vec![ALPN.to_vec()])
                    .bind_addr("127.0.0.1:0")?
                    .bind()
                    .await?,
            )
        };
        let (peer, other) = (bind().await?, bind().await?);
        for server in [&peer, &other] {
            let server = server.clone();
            tokio::spawn(async move {
                while let Some(incoming) = server.accept().await {
                    let _ = incoming.await;
                }
            });
        }
        let old_address = EndpointAddr::from_parts(peer.id(), other.addr().addrs);
        let client = bind().await?;
        let error = timeout(CONNECT_TIMEOUT, client.connect(old_address, ALPN))
            .await?
            .err()
            .context("connected to another daemon")?;
        let error = anyhow::Error::from(error);
        assert!(answered_by_another(&error), "{error:?}");

        let client = bind().await?;
        let connected = timeout(CONNECT_TIMEOUT, client.connect(peer.addr(), ALPN)).await?;
        assert!(connected.is_ok());

        // Nobody there, or a daemon of another version, is something else.
        let refused = timeout(CONNECT_TIMEOUT, client.connect(peer.addr(), b"/other/1")).await?;
        let refused = anyhow::Error::from(refused.err().context("connected")?);
        assert!(!answered_by_another(&refused), "{refused:?}");
        assert!(!answered_by_another(&anyhow::anyhow!(
            "deadline has elapsed"
        )));
        Ok(())
    }

    async fn connected_streams() -> Result<(
        Endpoint,
        Endpoint,
        IrohEndpointConnection,
        SendStream,
        RecvStream,
    )> {
        let server = Endpoint::builder(presets::Minimal)
            .alpns(vec![ALPN.to_vec()])
            .bind_addr("127.0.0.1:0")?
            .bind()
            .await?;
        let client = Endpoint::builder(presets::Minimal)
            .bind_addr("127.0.0.1:0")?
            .bind()
            .await?;
        let (outgoing, incoming) = tokio::join!(client.connect(server.addr(), ALPN), async {
            server
                .accept()
                .await
                .context("No incoming connection")?
                .await
                .context("Accept failed")
        });
        let outgoing = outgoing?;
        let incoming = incoming?;
        let (mut send, _) = outgoing.open_bi().await?;
        send.write_all(&[0]).await?;
        let (_, mut receive) = incoming.accept_bi().await?;
        receive.read_exact(&mut [0]).await?;
        Ok((server, client, incoming, send, receive))
    }

    #[tokio::test]
    async fn idle_writer_sends_heartbeats_and_preserves_message_framing() -> Result<()> {
        timeout(Duration::from_secs(15), async {
            let (_server, _client, _conn, send, mut receive) = connected_streams().await?;
            let (tx, rx) = mpsc::channel(1);
            let writer = tokio::spawn(PeerMessageStream::write_loop(send, rx));
            assert!(matches!(PeerMessageStream::read_next(&mut receive).await?, PeerMessage::Heartbeat));
            tx.send(PeerMessage::Hello("history".into())).await?;
            assert!(matches!(PeerMessageStream::read_next(&mut receive).await?, PeerMessage::Hello(id) if id == "history"));
            assert!(matches!(PeerMessageStream::read_next(&mut receive).await?, PeerMessage::Heartbeat));
            drop(tx);
            writer.await??;
            Ok::<_, anyhow::Error>(())
        }).await?
    }

    #[tokio::test]
    async fn stalled_partial_frame_closes_connection_for_reconnect() -> Result<()> {
        timeout(Duration::from_secs(15), async {
            let (_server, _client, conn, mut send, receive) = connected_streams().await?;
            let (tx, mut rx) = mpsc::channel(1);
            let reader = tokio::spawn(PeerMessageStream::read_loop(receive, tx, conn.clone()));
            send.write_all(&[0, 0]).await?;
            let error = rx
                .recv()
                .await
                .context("Reader dropped its result")?
                .err()
                .context("Stalled frame was accepted")?;
            assert!(error.is::<tokio::time::error::Elapsed>(), "{error:#}");
            assert!(conn.close_reason().is_some());
            reader.await??;
            Ok::<_, anyhow::Error>(())
        })
        .await?
    }

    #[tokio::test]
    async fn stalled_peer_reconnects_with_a_new_generation() -> Result<()> {
        timeout(Duration::from_secs(20), async {
            let server = Endpoint::builder(presets::Minimal)
                .alpns(vec![ALPN.to_vec()])
                .bind_addr("127.0.0.1:0")?
                .bind()
                .await?;
            let client = Endpoint::builder(presets::Minimal)
                .bind_addr("127.0.0.1:0")?
                .bind()
                .await?;
            let directory = tempfile::tempdir()?;
            fs::create_dir(directory.path().join(".teamtypev"))?;
            let config = AppConfig {
                base_dir: directory.path().into(),
                ..AppConfig::default()
            };
            let document_handle = DocumentActorHandle::new(&config, false, false).expect("starts");
            let (message_tx, message_rx) = mpsc::channel(1);
            let passphrase = SecretKey::from_bytes(&[42; 32]);
            let mut actor = EndpointActor::new(
                client,
                message_rx,
                message_tx,
                document_handle,
                passphrase.clone(),
                config,
            );
            // Redial at once, whatever the connection's age, so that no timing margin is needed.
            actor.links.set_short_lived(Duration::ZERO);
            let (response_tx, response_rx) = oneshot::channel();
            let initial = EndpointMessage::Connect {
                secret_address: SecretAddress {
                    endpoint_addr: server.addr(),
                    passphrase: passphrase.clone(),
                },
                response_tx: Some(response_tx),
                previous_attempts: 0,
                generation: None,
            };
            // Connects run in a task that reports back through the actor's own channel.
            let (connected, incoming) = tokio::join!(
                async {
                    actor.handle_message(initial).await;
                    let finished = actor.message_rx.recv().await.context("No connect result")?;
                    actor.handle_message(finished).await;
                    Ok::<_, anyhow::Error>(())
                },
                async {
                    server
                        .accept()
                        .await
                        .context("No initial connection")?
                        .await
                        .context("Initial accept failed")
                }
            );
            connected?;
            response_rx.await??;
            let incoming = incoming?;
            let (_silent_send, mut receive) = incoming.accept_bi().await?;
            let mut received_passphrase = [0; 32];
            receive.read_exact(&mut received_passphrase).await?;
            assert_eq!(received_passphrase, passphrase.to_bytes());
            let generation = actor
                .links
                .generation(server.id())
                .context("no generation")?;

            let reconnect = actor
                .message_rx
                .recv()
                .await
                .context("No reconnect request")?;
            assert!(matches!(
                &reconnect,
                EndpointMessage::SyncEnded {
                    outcome: Outcome::Synced,
                    ..
                }
            ));
            let (connected, replacement) = tokio::join!(
                async {
                    actor.handle_message(reconnect).await;
                    let finished = actor
                        .message_rx
                        .recv()
                        .await
                        .context("No reconnect result")?;
                    anyhow::ensure!(
                        matches!(&finished, EndpointMessage::Connected {
                            previous_attempts: 1, generation: next, ..
                        } if *next > generation),
                        "the redial must be an attempt of a new generation"
                    );
                    actor.handle_message(finished).await;
                    Ok::<_, anyhow::Error>(())
                },
                async {
                    server
                        .accept()
                        .await
                        .context("No replacement connection")?
                        .await
                        .context("Replacement accept failed")
                }
            );
            connected?;
            let replacement = replacement?;
            assert!(actor.links.generation(server.id()) > Some(generation));
            let (_send, mut receive) = replacement.accept_bi().await?;
            receive.read_exact(&mut received_passphrase).await?;
            assert_eq!(received_passphrase, passphrase.to_bytes());
            for task in actor.tasks.values() {
                task.abort.abort();
            }
            Ok::<_, anyhow::Error>(())
        })
        .await?
    }

    /// An actor whose sync task runs on a real connection (`ConnId(7)`, we are the acceptor);
    /// `remote` is the other end.
    struct SyncFixture {
        actor: EndpointActor,
        remote: IrohEndpointConnection,
        passphrase: SecretKey,
        _server: Endpoint,
        _client: Endpoint,
        _dir: tempfile::TempDir,
    }

    const SYNC_CONN: ConnId = ConnId(7);

    async fn started_sync() -> Result<SyncFixture> {
        let server = Endpoint::builder(presets::Minimal)
            .alpns(vec![ALPN.to_vec()])
            .bind_addr("127.0.0.1:0")?
            .bind()
            .await?;
        let client = Endpoint::builder(presets::Minimal)
            .bind_addr("127.0.0.1:0")?
            .bind()
            .await?;
        let (remote, local) = tokio::join!(client.connect(server.addr(), ALPN), async {
            server
                .accept()
                .await
                .context("No incoming connection")?
                .await
                .context("Accept failed")
        });
        let (remote, local) = (remote?, local?);
        let dir = tempfile::tempdir()?;
        fs::create_dir(dir.path().join(".teamtypev"))?;
        let config = AppConfig {
            base_dir: dir.path().into(),
            ..AppConfig::default()
        };
        let document_handle = DocumentActorHandle::new(&config, false, false).expect("starts");
        let (message_tx, message_rx) = mpsc::channel(8);
        let passphrase = SecretKey::from_bytes(&[42; 32]);
        let mut actor = EndpointActor::new(
            server.clone(),
            message_rx,
            message_tx,
            document_handle,
            passphrase.clone(),
            config,
        );
        let mut origin = Origin::default();
        origin.conns.insert(SYNC_CONN, local);
        let effect = Effect::StartSync {
            peer: client.id(),
            conn: SYNC_CONN,
            role: Role::Acceptor,
            redial: None,
        };
        actor.perform(effect, &mut origin).await;
        Ok(SyncFixture {
            actor,
            remote,
            passphrase,
            _server: server,
            _client: client,
            _dir: dir,
        })
    }

    /// The actor hears of the end of the sync task once, with `outcome`, and of nothing more.
    async fn assert_one_end(actor: &mut EndpointActor, expected: Outcome) -> Result<()> {
        let message = timeout(Duration::from_secs(10), actor.message_rx.recv())
            .await?
            .context("The actor's channel closed")?;
        match message {
            EndpointMessage::SyncEnded { conn, outcome, .. } => {
                assert_eq!(conn, SYNC_CONN);
                assert_eq!(outcome, expected);
            }
            _ => anyhow::bail!("expected the end of the sync task"),
        }
        assert!(
            timeout(Duration::from_millis(500), actor.message_rx.recv())
                .await
                .is_err(),
            "the end of a sync task is reported once"
        );
        Ok(())
    }

    #[tokio::test]
    async fn aborted_sync_task_reports_its_end_once() -> Result<()> {
        let mut fixture = started_sync().await?;
        let mut origin = Origin::default();
        let abort = Effect::AbortSync { conn: SYNC_CONN };
        fixture.actor.perform(abort, &mut origin).await;
        assert_one_end(&mut fixture.actor, Outcome::Crashed).await
    }

    #[tokio::test]
    async fn sync_task_that_fails_its_handshake_reports_its_end_once() -> Result<()> {
        let mut fixture = started_sync().await?;
        fixture.remote.close(0u32.into(), b"gone");
        assert_one_end(&mut fixture.actor, Outcome::NoHandshake).await
    }

    #[tokio::test]
    async fn sync_task_on_a_refused_connection_reports_refusal() -> Result<()> {
        let mut fixture = started_sync().await?;
        fixture
            .remote
            .close(DUPLICATE_CLOSE_CODE.into(), b"duplicate connection");
        assert_one_end(&mut fixture.actor, Outcome::Refused).await
    }

    #[tokio::test]
    async fn sync_task_that_worked_reports_its_end_once() -> Result<()> {
        let mut fixture = started_sync().await?;
        let (mut send, _recv) = fixture.remote.open_bi().await?;
        send.write_all(&fixture.passphrase.to_bytes()).await?;
        // The handshake finishes once the acceptor has read the passphrase.
        sleep(Duration::from_millis(500)).await;
        fixture.remote.close(0u32.into(), b"done");
        assert_one_end(&mut fixture.actor, Outcome::Synced).await
    }

    #[tokio::test]
    async fn connecting_after_the_actor_stopped_is_an_error() -> Result<()> {
        let (message_tx, message_rx) = mpsc::channel(1);
        drop(message_rx);
        let manager = ConnectionManager {
            message_tx,
            secret_address: String::new(),
        };
        let address = format!(
            "{}#{}",
            SecretKey::from_bytes(&[3; 32]).public(),
            data_encoding::HEXLOWER.encode(&[4; 32])
        );
        assert!(manager.connect(address).await.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn progressing_frame_can_take_longer_than_peer_timeout() -> Result<()> {
        timeout(Duration::from_secs(20), async {
            let (_server, _client, _conn, mut send, mut receive) = connected_streams().await?;
            let bytes = to_allocvec(&PeerMessage::Hello("progress".into()))?;
            let sender = tokio::spawn(async move {
                send.write_all(&u32::try_from(bytes.len())?.to_be_bytes()).await?;
                for byte in bytes {
                    sleep(Duration::from_secs(1)).await;
                    send.write_all(&[byte]).await?;
                }
                Ok::<_, anyhow::Error>(send)
            });
            let started = tokio::time::Instant::now();
            assert!(matches!(PeerMessageStream::read_next(&mut receive).await?, PeerMessage::Hello(id) if id == "progress"));
            assert!(started.elapsed() > PEER_TIMEOUT);
            let _send = sender.await??;
            Ok::<_, anyhow::Error>(())
        }).await?
    }

    struct TestPeer {
        _dir: tempfile::TempDir,
        message_tx: mpsc::Sender<EndpointMessage>,
        address: SecretAddress,
        key: SecretKey,
        task: JoinHandle<()>,
    }

    async fn test_peer() -> Result<TestPeer> {
        test_peer_with(SecretKey::generate(), SecretKey::generate(), None).await
    }

    /// A test daemon with the given endpoint key and passphrase, bound to `addr` if given.
    async fn test_peer_with(
        key: SecretKey,
        passphrase: SecretKey,
        addr: Option<std::net::SocketAddr>,
    ) -> Result<TestPeer> {
        use crate::daemon::DocumentActorHandle;
        let dir = tempfile::tempdir()?;
        let app_config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        };
        let handle = DocumentActorHandle::new(&app_config, false, false).expect("starts");
        let mut builder = Endpoint::builder(presets::Minimal)
            .secret_key(key.clone())
            .alpns(vec![ALPN.to_vec()]);
        if let Some(addr) = addr {
            builder = builder.bind_addr(addr)?;
        }
        let endpoint = builder.bind().await?;
        let (message_tx, message_rx) = mpsc::channel(8);
        let address = SecretAddress {
            endpoint_addr: endpoint.addr(),
            passphrase: passphrase.clone(),
        };
        let mut actor = EndpointActor::new(
            endpoint,
            message_rx,
            message_tx.clone(),
            handle,
            passphrase,
            app_config,
        );
        let task = tokio::spawn(async move { actor.run().await });
        Ok(TestPeer {
            _dir: dir,
            message_tx,
            address,
            key,
            task,
        })
    }

    async fn dial(from: &TestPeer, to: &TestPeer) -> Result<()> {
        from.message_tx
            .send(EndpointMessage::Connect {
                secret_address: SecretAddress {
                    endpoint_addr: to.address.endpoint_addr.clone(),
                    passphrase: to.address.passphrase.clone(),
                },
                response_tx: None,
                previous_attempts: 0,
                generation: None,
            })
            .await?;
        Ok(())
    }

    async fn live(from: &TestPeer, to: &TestPeer) -> Result<bool> {
        let (response_tx, response_rx) = oneshot::channel();
        from.message_tx
            .send(EndpointMessage::Live {
                peer_id: to.address.endpoint_addr.id,
                response_tx,
            })
            .await?;
        Ok(response_rx.await?)
    }

    /// All pairs of `peers` are connected on both sides, and stay so for a moment.
    async fn all_connected(peers: &[TestPeer]) -> Result<bool> {
        for round in 0..2 {
            let mut ok = false;
            for _ in 0..if round == 0 { 150 } else { 1 } {
                ok = true;
                for (i, a) in peers.iter().enumerate() {
                    for (j, b) in peers.iter().enumerate() {
                        ok &= i == j || live(a, b).await?;
                    }
                }
                if ok {
                    break;
                }
                sleep(Duration::from_millis(100)).await;
            }
            if !ok {
                return Ok(false);
            }
            // a connection about to be cancelled does not survive this
            sleep(Duration::from_millis(700)).await;
        }
        Ok(true)
    }

    /// Daemons that were told to connect to each other, at the same moment, must end up connected
    /// (each connection attempt used to cancel the other side's, leaving none): two daemons, and
    /// three or four with every pair joined in both directions (cycles included).
    #[tokio::test]
    async fn simultaneous_mutual_joins_end_up_connected() -> Result<()> {
        for (size, rounds) in [(2, 6), (3, 3), (4, 2)] {
            for round in 0..rounds {
                let mut peers = vec![];
                for _ in 0..size {
                    peers.push(test_peer().await?);
                }
                for (i, from) in peers.iter().enumerate() {
                    for (j, to) in peers.iter().enumerate() {
                        if i != j {
                            dial(from, to).await?;
                        }
                    }
                }
                assert!(
                    all_connected(&peers).await?,
                    "{size} mutually joined daemons did not all connect (round {round})"
                );
                for peer in peers {
                    peer.task.abort();
                }
            }
        }
        Ok(())
    }

    /// A ring (each daemon dials the next, so every pair has one dialer or two) and a daemon that
    /// restarts with a new id and dials in again.
    #[tokio::test]
    async fn ring_and_restart_with_new_id_connect() -> Result<()> {
        let mut peers = vec![];
        for _ in 0..3 {
            peers.push(test_peer().await?);
        }
        for i in 0..3 {
            dial(&peers[i], &peers[(i + 1) % 3]).await?;
        }
        assert!(all_connected(&peers).await?, "ring did not connect");
        // peer 2 restarts under a new id; it dials the other two, which still hold a dead entry
        let old = peers.pop().expect("three peers");
        old.task.abort();
        let restarted = test_peer().await?;
        dial(&restarted, &peers[0]).await?;
        dial(&restarted, &peers[1]).await?;
        peers.push(restarted);
        for _ in 0..100 {
            if live(&peers[2], &peers[0]).await?
                && live(&peers[0], &peers[2]).await?
                && live(&peers[2], &peers[1]).await?
                && live(&peers[1], &peers[2]).await?
            {
                return Ok(());
            }
            sleep(Duration::from_millis(100)).await;
        }
        panic!("restarted daemon did not connect");
    }

    /// Two daemons joined to each other; the one with the smaller id restarts (same key and
    /// address) without being told to join again. The other daemon, which was told to connect,
    /// must reconnect: it used to forget its dial when it accepted the other's connection.
    #[tokio::test]
    async fn accepted_peer_that_restarts_is_redialed() -> Result<()> {
        let (a, b) = (test_peer().await?, test_peer().await?);
        let (small, large) =
            if a.address.endpoint_addr.id.as_bytes() < b.address.endpoint_addr.id.as_bytes() {
                (a, b)
            } else {
                (b, a)
            };
        dial(&small, &large).await?;
        dial(&large, &small).await?;
        let pair = [small, large];
        assert!(all_connected(&pair).await?, "mutual join did not connect");
        let [small, large] = pair;
        let addr = small
            .address
            .endpoint_addr
            .ip_addrs()
            .next()
            .copied()
            .expect("ip addr");
        let passphrase = small.address.passphrase.clone();
        let small_key = small.key.clone();
        small.task.abort();
        let _ = small.task.await;
        let mut restarted = None;
        for _ in 0..50 {
            match test_peer_with(small_key.clone(), passphrase.clone(), Some(addr)).await {
                Ok(peer) => {
                    restarted = Some(peer);
                    break;
                }
                Err(_) => sleep(Duration::from_millis(100)).await,
            }
        }
        let restarted = restarted.expect("rebind the restarted daemon");
        let pair = [restarted, large];
        assert!(
            all_connected(&pair).await?,
            "the daemon told to connect did not redial the restarted peer"
        );
        Ok(())
    }

    /// The tie-break only holds back an incoming connection while our own dial can still work.
    #[tokio::test]
    async fn duplicate_refusal_depends_on_ids_and_dial_health() -> Result<()> {
        let endpoint = Endpoint::builder(presets::Minimal).bind().await?;
        let mine = endpoint.id();
        let (message_tx, message_rx) = mpsc::channel(1);
        let dir = tempfile::tempdir()?;
        let app_config = AppConfig {
            base_dir: dir.path().to_path_buf(),
            ..Default::default()
        };
        let handle = DocumentActorHandle::new(&app_config, false, false).expect("starts");
        let mut actor = EndpointActor::new(
            endpoint,
            message_rx,
            message_tx,
            handle,
            SecretKey::generate(),
            app_config,
        );
        let mut smaller = None;
        let mut larger = None;
        while smaller.is_none() || larger.is_none() {
            let other = SecretKey::generate().public();
            if other.as_bytes() < mine.as_bytes() {
                smaller = Some(other);
            } else {
                larger = Some(other);
            }
        }
        let (smaller, larger) = (smaller.expect("smaller"), larger.expect("larger"));
        assert!(!actor.links.refuses_duplicate(larger), "not dialed: accept");
        actor.links.seed_dial(larger, 0, false);
        actor.links.seed_dial(smaller, 0, false);
        assert!(
            actor.links.refuses_duplicate(larger),
            "we are smaller and our dial works"
        );
        assert!(
            !actor.links.refuses_duplicate(smaller),
            "they are smaller: accept theirs"
        );
        actor.links.seed_dial(larger, 3, true);
        assert!(
            actor.links.refuses_duplicate(larger),
            "an attempt is in flight: refuse"
        );
        actor.links.seed_dial(larger, 3, false);
        assert!(
            !actor.links.refuses_duplicate(larger),
            "our dial keeps failing: accept"
        );
        Ok(())
    }
}
