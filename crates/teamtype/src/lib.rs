// SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
// SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>
// SPDX-FileCopyrightText: 2026 Caleb Maclennan <caleb@alerque.com>
//
// SPDX-License-Identifier: AGPL-3.0-or-later

#![doc = include_str!("../README.md")]

#[cfg(test)]
mod agent_keep_tests;
#[cfg(not(target_family = "wasm"))]
pub mod config;
#[cfg(not(target_family = "wasm"))]
mod conn_core;
#[cfg(not(target_family = "wasm"))]
pub mod daemon;
pub mod document;
#[cfg(not(target_family = "wasm"))]
pub mod editor;
#[cfg(not(target_family = "wasm"))]
pub mod editor_connection;
#[cfg(not(target_family = "wasm"))]
pub mod editor_protocol;
#[cfg(not(target_family = "wasm"))]
pub mod editor_session;
#[cfg(not(target_family = "wasm"))]
pub mod editor_session_shell;
#[cfg(test)]
mod editor_session_sim_tests;
#[cfg(not(target_family = "wasm"))]
pub mod exec;
#[cfg(not(target_family = "wasm"))]
pub mod file_core;
#[cfg(not(target_family = "wasm"))]
pub mod files;
#[cfg(test)]
mod files_real_tests;
#[cfg(test)]
mod files_sim_tests;
#[cfg(not(target_family = "wasm"))]
pub mod git_forward;
pub mod git_identity;
#[cfg(not(target_family = "wasm"))]
mod git_queue;
#[cfg(not(target_family = "wasm"))]
pub mod guide;
#[cfg(not(target_family = "wasm"))]
pub mod history;
#[cfg(not(target_family = "wasm"))]
pub mod jsonrpc_forwarder;
#[cfg(not(target_family = "wasm"))]
pub mod logging;
#[cfg(not(target_family = "wasm"))]
mod named_edits;
#[cfg(not(target_family = "wasm"))]
pub mod ot;
#[cfg(not(target_family = "wasm"))]
mod ot_core;
#[cfg(not(target_family = "wasm"))]
pub mod outbox;
#[cfg(test)]
mod patch_shape_tests;
pub mod path;
#[cfg(not(target_family = "wasm"))]
pub mod peer;
#[cfg_attr(target_family = "wasm", path = "perf_off.rs")]
pub mod perf;
mod position_core;
#[cfg(not(target_family = "wasm"))]
pub mod sandbox;
#[cfg(not(target_family = "wasm"))]
mod start;
#[cfg(not(target_family = "wasm"))]
pub mod store;
#[cfg(test)]
mod sync_liveness_tests;
#[cfg(not(target_family = "wasm"))]
pub mod trash;
pub mod types;
#[cfg(not(target_family = "wasm"))]
pub mod watcher;
pub mod wire;
pub mod wormhole;
#[cfg(not(target_family = "wasm"))]
mod written;
