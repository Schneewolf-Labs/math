# Written on the Wall II (Graffiti.pc) — small-graph falsification

**Status: in progress (2026-12-10). No claim yet.**

DeLaViña's *Written on the Wall II* is a list of conjectures produced by the
program Graffiti.pc: inequalities between graph invariants, stated for simple
connected graphs. Many are still open. Each one is a finite check on any given
graph, so the natural first move is to try every small graph.

Targets: the conjectures tagged `research open` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/`, commit `e45e048`, 2026-12-10) for
which that file records no pending proof or counterexample:
84, 180, 190, 199, 298, 384b, 389a (and its floor/ceil variants), 392f, 399c,
402, 418b, 434d, 434e.

Method: enumerate connected graphs with nauty `geng`, compute every invariant
by brute force, and evaluate each conjecture exactly as its Lean statement
reads. Two independent implementations (C and Python) are compared field by
field before any result is believed.

See `NOTES.md` for the lab notebook and `claims/` for per-claim status.
