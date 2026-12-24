// SPDX-FileCopyrightText: 2026 Sichang He
//
// SPDX-License-Identifier: AGPL-3.0-or-later

/**
 * An edit of a whole text, from its start to its end: a positive number keeps that many UTF-16 code
 * units, a negative one deletes them, and a string is inserted.
 */
export type Op = (number | string)[]

export interface Change {
    /** Offsets in the text before the edit. */
    start: number
    end: number
    text: string
}

function push(op: Op, part: number | string) {
    if (part === 0 || part === "") return
    const last = op[op.length - 1]
    if (typeof part === "string" && typeof last === "string") op[op.length - 1] = last + part
    else if (typeof part === "number" && typeof last === "number" && part > 0 === last > 0)
        op[op.length - 1] = last + part
    else op.push(part)
}

/** The edit that makes all `changes`, which do not overlap, to a text of `length`. */
export function opOf(changes: readonly Change[], length: number): Op {
    const op: Op = []
    let at = 0
    for (const {start, end, text} of [...changes].sort((a, b) => a.start - b.start || a.end - b.end)) {
        push(op, Math.max(0, start - at))
        push(op, text)
        push(op, start - end)
        at = end
    }
    push(op, Math.max(0, length - at))
    return op
}

export function changesOf(op: Op): Change[] {
    const changes: Change[] = []
    let at = 0
    let open: Change | undefined
    for (const part of op) {
        if (typeof part === "number" && part > 0) {
            at += part
            open = undefined
            continue
        }
        if (!open) changes.push((open = {start: at, end: at, text: ""}))
        if (typeof part === "string") open.text += part
        else open.end = at -= part
    }
    return changes
}

export function apply(text: string, op: Op): string {
    let result = ""
    let at = 0
    for (const part of op) {
        if (typeof part === "string") result += part
        else if (part > 0) result += text.slice(at, (at += part))
        else at -= part
    }
    return result
}

/** The edit that takes `op`, made to `text`, back. */
export function invert(text: string, op: Op): Op {
    const inverse: Op = []
    let at = 0
    for (const part of op) {
        if (typeof part === "string") push(inverse, -part.length)
        else if (part > 0) (push(inverse, part), (at += part))
        else push(inverse, text.slice(at, (at -= part)))
    }
    return inverse
}

/** Reads an edit in pieces. */
class Reader {
    private index = 0
    private rest: number | string | undefined
    constructor(private readonly op: Op) {
        this.rest = op[0]
    }
    peek() {
        return this.rest
    }
    /** The next `count` units of the current part, or all of it. */
    take(count = Infinity): number | string {
        const part = this.rest!
        const size = typeof part === "string" ? part.length : Math.abs(part)
        if (count >= size) {
            this.rest = this.op[++this.index]
            return part
        }
        if (typeof part === "string") {
            this.rest = part.slice(count)
            return part.slice(0, count)
        }
        this.rest = part - Math.sign(part) * count
        return Math.sign(part) * count
    }
}

/** One edit that does `first` and then `second`. */
export function compose(first: Op, second: Op): Op {
    const [a, b] = [new Reader(first), new Reader(second)]
    const both: Op = []
    for (;;) {
        const [x, y] = [a.peek(), b.peek()]
        if (typeof x === "number" && x < 0) push(both, a.take())
        else if (typeof y === "string") push(both, b.take())
        else if (x === undefined || y === undefined) return both
        else {
            const size = Math.min(typeof x === "string" ? x.length : x, Math.abs(y))
            const [part, kept] = [a.take(size), (b.take(size) as number) > 0]
            if (kept) push(both, part)
            else if (typeof part === "number") push(both, -part)
        }
    }
}

/**
 * `mine` and `theirs` edit the same text. Returns `mine` as an edit of the text after `theirs`, and
 * `theirs` as one of the text after `mine`; either way round, both give the same text. The first
 * deletes only what `mine` deleted, never what `theirs` inserted.
 */
export function transform(mine: Op, theirs: Op): [Op, Op] {
    const [a, b] = [new Reader(mine), new Reader(theirs)]
    const [mineAfter, theirsAfter]: [Op, Op] = [[], []]
    for (;;) {
        const [x, y] = [a.peek(), b.peek()]
        if (typeof x === "string") {
            push(mineAfter, x)
            push(theirsAfter, x.length)
            a.take()
        } else if (typeof y === "string") {
            push(mineAfter, y.length)
            push(theirsAfter, y)
            b.take()
        } else if (x === undefined || y === undefined) return [mineAfter, theirsAfter]
        else {
            const size = Math.min(Math.abs(x), Math.abs(y))
            a.take(size)
            b.take(size)
            if (y > 0) push(mineAfter, x > 0 ? size : -size)
            if (x > 0) push(theirsAfter, y > 0 ? size : -size)
        }
    }
}

/** `change` of `before` without what stays the same at its start and end. */
function trimmed(before: string, {start, end, text}: Change): Change {
    let [from, to] = [0, text.length]
    while (start < end && from < to && before[start] === text[from]) (start++, from++)
    // VS Code has no position inside a surrogate pair.
    if (from > 0 && /[\ud800-\udbff]/.test(text[from - 1])) (start--, from--)
    while (end > start && to > from && before[end - 1] === text[to - 1]) (end--, to--)
    if (to < text.length && /[\udc00-\udfff]/.test(text[to])) (end++, to++)
    return {start, end, text: text.slice(from, to)}
}

const MAX_STEPS = 1000
/** Typing after a longer pause is a step of its own. */
const PAUSE_MS = 2000

/**
 * What the user did in a tab that others edit too. VS Code's own history also holds the edits of
 * the others, as it has no way for an extension to leave them out: its undo takes them back for
 * everyone. Each step here is the edit that takes something of the user back; the last one fits the
 * current text, each other one the text after the one behind it. An edit of others moves them all.
 */
export class History {
    private undoSteps: Op[] = []
    private redoSteps: Op[] = []
    /** The stretches (one per cursor) that the last step typed or deleted at, while typing may continue it. */
    private typing: {stretches: {from: number; to: number}[]; deleting: boolean; time: number} | undefined

    constructor(public text: string) {}

    /** The user, or something they started, made `changes`, which gave the text `after`. */
    local(changes: readonly Change[], after: string, now = Date.now()) {
        const op = this.edit(changes, after)
        const inverse = invert(this.text, op)
        const made = changesOf(op)
        if (!made.length) return
        const continued = this.continues(made, now)
        const last = this.undoSteps[this.undoSteps.length - 1]
        if (continued && last) this.undoSteps[this.undoSteps.length - 1] = compose(inverse, last)
        else this.undoSteps.push(inverse)
        if (this.undoSteps.length > MAX_STEPS) this.undoSteps.shift()
        this.redoSteps = []
        let moved = 0
        const stretches = made.map(({start, end, text}, i) => {
            const from = (continued ? Math.min(this.typing!.stretches[i].from, start) : start) + moved
            const to = start + text.length + moved
            moved += text.length - (end - start)
            return {from, to}
        })
        const newLine = made.some((change) => /[\r\n]/.test(change.text))
        this.typing = newLine ? undefined : {stretches, deleting: !made[0].text, time: now}
        this.text = after
    }

    /** Somebody else made `changes`, which gave the text `after`. */
    remote(changes: readonly Change[], after: string) {
        const op = this.edit(changes, after)
        this.undoSteps = moved(this.undoSteps, op)
        this.redoSteps = moved(this.redoSteps, op)
        if (this.typing) {
            const move = (at: number) =>
                changesOf(op).reduce(
                    (to, c) => (c.start >= at ? to : to + c.text.length - (Math.min(c.end, at) - c.start)),
                    at,
                )
            const stretches = this.typing.stretches.map(({from, to}) => ({from: move(from), to: move(to)}))
            this.typing = {...this.typing, stretches}
        }
        this.text = after
    }

    /** What an undo or redo would change now, and the text after it. */
    next(kind: "undo" | "redo"): {changes: Change[]; text: string} | undefined {
        const steps = kind === "undo" ? this.undoSteps : this.redoSteps
        const op = steps[steps.length - 1]
        return op && {changes: changesOf(op), text: apply(this.text, op)}
    }

    /** The change that `next` returned was made. */
    done(kind: "undo" | "redo") {
        const [from, to] = kind === "undo" ? [this.undoSteps, this.redoSteps] : [this.redoSteps, this.undoSteps]
        const op = from.pop()
        if (!op) return
        to.push(invert(this.text, op))
        this.text = apply(this.text, op)
        this.typing = undefined
    }

    /** Forgets the change that `next` returned: the tab cannot make it. */
    drop(kind: "undo" | "redo") {
        const steps = kind === "undo" ? this.undoSteps : this.redoSteps
        steps.pop()
        this.typing = undefined
    }

    private edit(changes: readonly Change[], after: string): Op {
        const trim = (change: Change) => trimmed(this.text, change)
        const op = opOf(changes.map(trim), this.text.length)
        if (apply(this.text, op) === after) return op
        return opOf([trim({start: 0, end: this.text.length, text: after})], this.text.length)
    }

    /** Whether `changes` go on with the typing or deleting of the last step, word by word. */
    private continues(changes: readonly Change[], now: number): boolean {
        const last = this.typing
        if (!last || now - last.time > PAUSE_MS || changes.length !== last.stretches.length) return false
        return changes.every(({start, end, text}, i) => {
            const {from, to} = last.stretches[i]
            if (last.deleting !== !text) return false
            if (!text) return end === to || start === to
            const startsSpace = /^\s/.test(text) && /\S/.test(this.text[start - 1] ?? " ")
            // An input method replaces what it just typed.
            return end === to && start >= from && !startsSpace
        })
    }
}

/** `steps` after `op` was made to the current text, without those that have nothing left to change. */
function moved(steps: readonly Op[], op: Op): Op[] {
    const result: Op[] = []
    for (let i = steps.length - 1; i >= 0; i--) {
        const [step, rest] = transform(steps[i], op)
        if (changesOf(step).length) result.push(step)
        op = rest
    }
    return result.reverse()
}
