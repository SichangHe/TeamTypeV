// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

use std::path::Path;

use serde_json::Value as JSONValue;
use teamtypev::sandbox;
use tokio::{
    io::{AsyncBufReadExt, AsyncWriteExt, BufReader, BufWriter, split},
    net::UnixListener,
    sync::mpsc,
    time::Duration,
};

const RECEIVE_LIMIT: Duration = Duration::from_secs(20);

pub struct MockSocket {
    writer_tx: mpsc::Sender<String>,
    reader_rx: mpsc::Receiver<String>,
}

impl MockSocket {
    pub fn new(socket_path: &Path) -> Self {
        let socket_dir = socket_path
            .parent()
            .expect("The constructed socket paths should be in a directory");
        if sandbox::exists(socket_dir, socket_path).expect("Could not check for socket existence") {
            sandbox::remove_file(socket_dir, socket_path).expect("Could not remove socket");
        }

        let listener = UnixListener::bind(socket_path).expect("Could not bind to socket");
        let (writer_tx, mut writer_rx) = mpsc::channel::<String>(1);
        let (reader_tx, reader_rx) = mpsc::channel::<String>(1);

        tokio::spawn(async move {
            let (socket, _) = listener
                .accept()
                .await
                .expect("Could not accept connection");

            let (reader, writer) = split(socket);
            let mut writer = BufWriter::new(writer);
            let mut reader = BufReader::new(reader);

            tokio::spawn(async move {
                while let Some(message) = writer_rx.recv().await {
                    writer
                        .write_all(message.as_bytes())
                        .await
                        .expect("Could not write to socket");
                    writer.flush().await.expect("Could not flush socket");
                }
            });

            tokio::spawn(async move {
                let mut buffer = String::new();
                while reader.read_line(&mut buffer).await.is_ok() {
                    reader_tx
                        .send(buffer.clone())
                        .await
                        .expect("Could not send message to reader channel");
                    buffer.clear();
                }
            });
        });

        Self {
            writer_tx,
            reader_rx,
        }
    }

    pub async fn send(&self, message: &str) {
        self.writer_tx
            .send(message.to_string())
            .await
            .expect("Could not send message");
    }

    /// # Panics
    ///
    /// Will panic if nothing comes in 20 s, so that a test whose stand-in does not answer as the
    /// client expects fails and says where.
    pub async fn recv(&mut self) -> JSONValue {
        let line = tokio::time::timeout(RECEIVE_LIMIT, self.reader_rx.recv())
            .await
            .expect("No message from `teamtypev client` in 20 s")
            .expect("Could not receive message");
        serde_json::from_str(&line).expect("Could not parse JSON")
    }

    pub async fn acknowledge_open(&mut self) -> JSONValue {
        let mut json = self.recv().await;
        if json
            .get("method")
            .is_some_and(|method| method == "daemonWriter")
        {
            self.send(&format!(
                "{}\n",
                serde_json::json!({"jsonrpc":"2.0", "id":json["id"], "result":{"namedEdits":1}})
            ))
            .await;
            json = self.recv().await;
        }
        if json.get("method").unwrap() == "open" {
            let id = json.get("id").unwrap();
            let response = serde_json::json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": "success"
            });
            self.send(&response.to_string()).await;
            self.send("\n").await;
            // Wait a bit so that Neovim can boot up its change tracking.
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
        json
    }
}
