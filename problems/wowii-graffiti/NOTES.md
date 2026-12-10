# NOTES — wowii-graffiti

## 2026-12-10

- Picked targets from formal-conjectures @ e45e048: WOWII conjectures tagged
  `research open` with no pending-submission note in the file. Conjectures
  with a pending note (111, 133, 137, 157, 169, 177, 183, 189, 356, 392e, 394,
  395a, 40) are skipped: someone already has a proof or counterexample in.
- Prior work: several 2026 papers report WOWII counterexamples, smallest at
  10+ vertices. Expect the survivors to hold for all graphs on <= 10 vertices;
  the interesting range is n = 11 and structured families.
- nauty 2.9.3 built in ~/opt/nauty2_9_3 (`geng -c 7` gives 853).
- Conj 84 (tree >= 2 rad / delta): for delta >= 2 it follows from
  tree >= path >= 2 rad - 1 (Erdős–Saks–Sós) when 2 rad - 1 >= rad, i.e.
  always. So only delta = 1 is open, where it reads tree >= 2 rad.
  Status: informal, not checked against the literature yet.
