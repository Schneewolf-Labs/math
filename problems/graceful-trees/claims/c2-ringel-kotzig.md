# C2 (open problem, not ours): the Graceful Tree Conjecture (Ringel–Kotzig)

**Statement.** Every finite tree T with n vertices (m = n − 1 edges) has a graceful labeling: a bijection f : V(T) → {0, 1, …, m} such that the edge labels |f(u) − f(v)|, uv ∈ E(T), are exactly {1, …, m}.

- **Status:** `conjectured`. The problem has been open since 1964 (Ringel's problem, Kotzig's form; Rosa 1967 introduced the labeling as a "β-valuation"). **We do not claim it, and nothing in this directory is evidence beyond small cases.** C1 is a finite check. It says nothing about large trees.
- **Dependencies:** none. C1 is the small-n slice that we test, and a future phase may kernel-check it.
- **What is known (details and URLs in `NOTES.md` §Prior work):**
  - Exhaustive computational verification for all trees with **≤ 35 vertices**: Fang 2010, arXiv:1003.3045. Gallian's Dynamic Survey DS6 (29th ed., Nov 2026) still states this record. Earlier records: Aldred–McKay 1998 (≤ 27) and Horton 2003 (≤ 29). MathWorld mentions an unpublished verification through 39 vertices (Fang 2012); Gallian does not repeat it, so we treat it as unconfirmed.
  - Many special families are proved graceful, for example:
    - caterpillars, including paths and stars (Rosa 1967);
    - trees with at most 4 leaves (Huang–Kotzig–Rosa 1982);
    - trees of diameter at most 5 (Hrnčiar–Haviar 2001);
    - several restricted classes of lobsters.

    This list is recalled from memory and was not re-checked against Gallian DS6 in this phase. As far as we know, general lobsters are still open.
  - Asymptotic results: every large tree is *almost* graceful (Letzter–Pokrovskiy–Williams, arXiv:2511.11331, gracesize ≥ (1 − ε)n). Ringel's *packing* conjecture, a related but distinct problem, was proved by Montgomery–Pokrovskiy–Sudakov and by Keevash–Staden (2020).
  - Formal statement: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/GracefulLabeling.lean`. It is a Lean statement ending in `sorry` and tagged *research open*.
- **Lean signature (sketch, not written):** `∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → ∃ f : Fin n ≃ Fin n, (edge differences of f on T) = {1, …, n−1}`.
