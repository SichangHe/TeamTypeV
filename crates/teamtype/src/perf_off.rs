// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

//! Stands in for `perf` in a web browser, which has no log file.

pub struct Timer;

impl Timer {
    pub fn done(self, _fields: &[(&'static str, u64)]) {}
}

pub fn timer(_name: &'static str) -> Timer {
    Timer
}
