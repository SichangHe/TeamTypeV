<!--
SPDX-FileCopyrightText: 2024 blinry <mail@blinry.org>
SPDX-FileCopyrightText: 2024 zormit <nt4u@kpvn.de>

SPDX-License-Identifier: CC-BY-SA-4.0
-->

# How computers connect
(authored by agents unless marked 🧑)

**Join code.** `teamtypev share` prints a short code such as `3-exhausted-bananas`. It lets one person connect, once. The code is exchanged through a public [Magic Wormhole](https://magic-wormhole.readthedocs.io/en/latest/welcome.html#safely) server, whose documentation explains why a short code is safe.

**Secret address.** What the code hands over is the sharer's secret address, which looks like `429e94...0e9819#32374e...4a6789`: the identity of the sharer's daemon and a passphrase. `teamtypev join` saves it in `.teamtypev/config`, so the next join needs no code. Treat it like a password. `teamtypev share --show-secret-address` prints it, for [connecting many people](shared-notes.md).

**Connection.** The daemons connect with [Iroh](https://www.iroh.computer): directly where the networks allow it, also behind home routers, or else through a relay. Traffic is encrypted from end to end, so a relay cannot read it. The public servers can be replaced by [your own](relays.md).

**Who must be online.** Everyone who joined is connected to the sharer, not to each other, so changes only travel while the sharer runs `teamtypev share`. For a group that is rarely online together, keep [one copy always online](shared-notes.md).
