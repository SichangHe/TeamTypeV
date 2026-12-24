// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

import * as fs from "fs"
import * as path from "path"
import * as url from "url"

const realDirectories = new Map<string, string>()

/** `directory` with its symlinks resolved, or as spelled while it does not exist. */
function realDirectory(directory: string): string {
    let real = realDirectories.get(directory)
    if (real === undefined) {
        try {
            real = fs.realpathSync.native(directory)
        } catch {
            return directory
        }
        realDirectories.set(directory, real)
    }
    return real
}

/**
 * The one spelling of a `file:` URI. VS Code percent-encodes characters such as `()[]@'` that the
 * daemon leaves as they are, and the daemon names files under the resolved shared directory, not
 * under the symlink the person may have opened. The file name itself is not resolved: a symlinked
 * file must not stand for its target.
 */
export function fileKey(uri: string): string {
    const file = url.fileURLToPath(uri)
    return url.pathToFileURL(path.join(realDirectory(path.dirname(file)), path.basename(file))).href
}
