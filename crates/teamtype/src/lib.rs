// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

#![doc = include_str!("../README.md")]

#[cfg(test)]
mod agent_keep_tests;
pub mod config;
mod conn_core;
pub mod daemon;
mod disk_core;
pub mod document;
pub mod editor;
pub mod editor_connection;
pub mod editor_protocol;
pub mod git_forward;
pub mod git_identity;
mod git_queue;
pub mod guide;
pub mod history;
pub mod jsonrpc_forwarder;
pub mod logging;
pub mod ot;
mod ot_core;
#[cfg(test)]
mod patch_shape_tests;
pub mod path;
pub mod peer;
mod pending_core;
pub mod perf;
mod position_core;
pub mod sandbox;
#[cfg(test)]
mod sync_liveness_tests;
pub mod trash;
pub mod types;
pub mod watcher;
pub mod wormhole;
