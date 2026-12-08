# C4: concrete isomorphism transport; canonical enumeration de-risk stopped

**Status:** `lean-verified` for isomorphism equivalence and graceful transport;
canonical enumeration is an **unfinished experiment**, not a verified n≤7 result.
Date: 2026-12-08. Scope: parent arrays, standard Lean 4.19.0, no Mathlib.

## Completed statements

`VertexPerm n` stores forward and inverse functions on `Fin n`, with both
inverse identities. `SameEdge a b c d` is equality of unordered endpoint pairs.
`Adj p a b` means there is a nonroot i whose edge `{i, p.parent i}` equals
`{a,b}`. The definition is:

```lean
Iso {n : Nat} (p q : ParentArray n) : Prop :=
  ∃ s : VertexPerm n, ∀ a b,
    Adj p a b ↔ Adj q (s.toFun a) (s.toFun b)
```

The kernel accepts:

```lean
iso_equivalence (n : Nat) : Equivalence (@Iso n)

treeIsGraceful_iso_iff {n : Nat} {p q : ParentArray n} (h : Iso p q) :
  TreeIsGraceful p ↔ TreeIsGraceful q
```

Pulling a labeling back through the vertex permutation transports both
bijections in the existing graceful definition. Strict parent ordering ensures
that two indices of the same undirected edge coincide. This is an arbitrary-n
result over parent arrays; it does not claim a bridge to an external graph API.

`#print axioms` reports `[propext]` for equivalence and
`[propext, Quot.sound]` for graceful invariance. Both are in the CI/full
headline audits and the default import root. The final CI receipt is
[`../logs/lean_iso/ci.log`](../logs/lean_iso/ci.log).

## Attempted canonical form and stopping point

The candidate form is the first parent array in each class in structural
enumeration order. A finite vertex-map search prunes equality/adjacency
violations and unequal degrees. The proposed class-removal lists are generated
externally, but their exact filtering equations are checked with `decide +kernel`.

The independent numeric A000055 check succeeds for n=1..6:
**1, 1, 1, 2, 3, 6**. The n=7 target **11 has not been kernel-verified**.
The zero-based seventh-order stage 5, with 482 input arrays, exceeded the
chosen 3 GiB per-process guard at 3,169,336 KiB RSS and was terminated. This is
a resource failure, not a discovered wrong count or a mathematical obstruction.
The experiment was stopped at that point under the brief's de-risk policy.

The iso-test correctness proofs, canonical uniqueness, completeness up to iso,
and canonical graceful n≤7 theorem are **not proved**. Accordingly there is
**no canonical theorem to compare with the existing n≤9 result**. The existing
parent-array graceful theorem remains unchanged. No larger n was attempted.

The experimental sources are outside the active library. Reproduction steps,
partial count proof, and the exact trust boundary are in
[`../experiments/iso-enumeration/README.md`](../experiments/iso-enumeration/README.md).
Failure receipts are in [`../logs/lean_iso/`](../logs/lean_iso/).
