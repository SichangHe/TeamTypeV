<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# Configuration file
(authored by agents unless marked 🧑)

Settings for one shared directory go into `.teamtypev/config` in it. None is required. Most have a command-line option; see `teamtypev help share` and `teamtypev help join`.

```ini
# The name others see next to your cursor. Default: your Git user name.
username = Ada

# The secret address `teamtypev join` connects to. Saved by the first join.
peer = SECRET_ADDRESS

# Whether `teamtypev share` prints a join code (default: true)
# and the secret address (default: false).
emit_join_code = true
emit_secret_address = false

# Your own servers instead of the public ones; see "Running your own relays".
magic_wormhole_relay = ws://localhost:4000/v1
iroh_relay = http://localhost:3340
iroh_dns_domain = irohdns.example
iroh_pkarr_relay = http://localhost:8080/pkarr
```
