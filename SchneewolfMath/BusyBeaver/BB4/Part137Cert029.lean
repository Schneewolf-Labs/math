import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2018M : Machine 4 := unpackMachine4 9445395217
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 9509395217
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03cc3e0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 9573395217
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3d33f7cfd030403d00c3c300004c3d
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303fc3ef0c833233c8c03
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 9701395217
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 9765395217
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f833233cbc3e33f4c3df0f7c0100c3c300307cfd
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 9829395217
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccf2f0c8332f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 9893395217
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 10085395217
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 10277395217
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf230fbc3e33f7cfd00c3c300304332
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 11621395217
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 11685395217
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e0cc8cf2000cc32f3f40320304030f0c000133f7c32
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 11749395217
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f833233c800330cbcfd00c80c100c3c3033f7c32
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 11813395217
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 11941395217
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 12005395217
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e0cc8cf2000cc32f3f40320304030f0c000133f7c32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 12069395217
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0f833233c800330cbcfd00c80c100c3c3033f7c32
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 12133395217
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8003003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 12261395217
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccf2f0f800ff3f40fd33f7c3000c0c300304332
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 12325395217
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e33c803e00cfcfd03f4cfd300403030c3c300304332
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 12389395217
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccf2f0f800ff0cbcfd30c80c100c3c3033f4332
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 12453395217
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc03330cc00f33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 12645395217
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8033003fcfd0cc80c100c3c3033f4cf2
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 12709395217
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00ccc3ef0f800f03cbcfd0cc80c100c3c3033f4cf2
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 12773395217
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f0c03cf00f03fcc00f300fcc000f3c0f803320c3c800c1000c3f0303c3f40033
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 14117395217
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 15397395217
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0fc33233c8c3e0304cfd00c3c30f007cfd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16677395217
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33233cbc3e33f7cfd00c3c300307c32
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 18021395217
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4cc1f304cfd33c3cf000c3030f0c00c1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3ef00fc3ff0f833efff433233c8f3e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 18085395217
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccf2f0c8332f0f8cfdf3f700100c3c300304c32
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 18149395217
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0c100c3c300304cfd
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3ef00ccf2ccc8f32fccbcf2
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 18213395217
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbcfd0ccb0c100c3c300304cfd
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fc3efcc8cf2f3c8003
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 18405395217
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 18469395217
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fccf230fbc3e33f7cfd00c3c300304332
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 18533395217
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccf2f0fbc0333f7cfd00c3c300304332
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 18661395217
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 18725395217
noncomputable def c2053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f33c8c3ef0f8cfdf3f7c0100c3c300304332
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  decide +kernel
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 18789395217
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc33233cbc3e33f7cfd00c3c300307c32
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 18853395217
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 19045395217
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 19173395217
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 20517395297
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de0cae150077e72b854000f9cae130003832b84c00019cae130077800b854000f9ce5b0007783396c000019ce5b0007780196c000000000600ef48000180000e0ce5b00077e7396c0
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3832d9bd000f9cb66f4077832daa500019cb66740778003aa501df9cb6a94ef4e739b640000000c804ef48019b643bd20ce5b60ef4e7396d83bd20ce6d90000672d201
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027705247448) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3be00ce72bc0086739caf00200ce72bc0780019caf3be000672bc0780339caf3bea000163c07783394b601df9ce52d8003800379200019690e08077800048e000f9cb5e48ef80000caf
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e9b0339ce77a6d9ce739de9b0000ce701e79ce56dcefae7395b77a6c006739c07983395b73bea0ce56dcefa80195b73be19ce72bc07980195b700260ce56dc009e7395b7
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32320494767) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x339c833900339cb40018000), (unpackWindows 4 3 5 0x1de77a40038000), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027705247448) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32320494767) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 20517395497
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0ffcfd0cc8cf2f3f00c100c3c3033f0cfd
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 21797395217
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 23077395257
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe33cbc320ccbc3ef3f40c133f7c0c00c3c30c004c32
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 23077395457
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0f8cf230f8cfef3f40c133f7c3c00c3c30f004332
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 24485395217
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c80ffd00cc8f0fd000c3f0300030403fd
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffcf0ff03f0ff03f0c3fc03ff
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 24613395217
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff03ffcf0ff03f0ff03f00ffc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 24741395217
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320c3c80cc13c3f4fffdfcfc3fff0000c3f03003cc000c1
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc0fcf0ff3c0f8ff3e03f0c33ff
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 24933395217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc3e0f3c8f03e00cc8fcfd3fff430f200307f3f0fffc3fc30000c3f030ffcc0f0fd
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffcfcff0cffc0fffffcfff03fff0fc0f030000c0c0303f0cf0ff
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 25125395217
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c83ffd00cc8f0fd000c3f0300030433fd
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ff03fcff03f3c3fcf3ff
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 25253395217
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffcf0ff03fcff03f0cffc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 25573395217
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff03fcff03f3c3fc03320c3c800c1000c3f0303c3f4f03e
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 2597411297
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74df249851380006e126144e0001b009851381d37c026144e0001b249851384cb50024984c132d4249261300000000000c0074cb0000030000002145d0c0132d484926130
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7616009849451d85892612514000045d0c4011d8580000243401d30000dd2d007609849856074cb261454740001c00dd613000078517584c007600009856000000000c401
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128503351103800) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xb50c261249850000000c41c08b50c009249852d43092492614b50c8492498500000985175b401d326145d7d1d32c92613944000700984e610001e12613984b50c00024985
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d80000d67700760985159dd32d400984c474cb509261311d32d484984c470001d17434c48000026139b1e0074c00002c3801d385174b0e0001c00034c4801d326139f2e
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1949370114) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129839085930821) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x212612498402618517498512612612492492402490002517430000c0000), (unpackWindows 6 3 6 0x76132d40074c74cb0001c0000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128503351103800) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1949370114) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129839085930821) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 3877411297
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6fafde53da8000f6940038f7d6590000fd8c804f14efaf96c0000000c8040788003da501ec01efb4000c8f7d7b0000e01eed12d44800018000000000600f1480001800001d7ec6024a4800396c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b0003a6f5264000143e2990f7d53f0001beb32780038003892000efd8e249325007b4f63da800012380006c6438201e20001239325000038251ce0000e0a4a3800038200000190e08078f5fb48e
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993076970370) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3df7afd807bdf5efd8c0018000), (unpackWindows 13 3 5 0xf63da914c949900f14c9478a64a4c94751ce739c0038000), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993076970370) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 7717411297
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000db8c804ef48e4d85c000e01c9b40003a9b26d03bd2d936170003a9b9a3c3bd23929b0000049b718000000000600ef48000180000e01e68f0ef4b64a6c0
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a000396701e9253659de980072537000e000de48003b6e37927a60a6c94dc0005c6438201de0001238077c94dca50000d936e740778003ca500000190e08077c9b748e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14998429) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126dd4d900726c9a39364a6b64a1c94db8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14998429) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 8997411297
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01eed1000c80747b00032a7d1ec0f1e8e8a7b000000000600f148000180000147ec600f1ebe8a7b0
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01d1964f148e8a6493c52fa299240003f632013c523a3e5b0f14be8f96c0000000c8040788003da5
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983546692) c2073tll c2073tlr
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ed453e9be29929f453f01ec000e9bc078d14cea600003a332780003e8cc9e8a6401d14fc003800389201e20001238078d1fb48e00000190e080000e8fde50000fa3f794078d14fdf50001b190e08003bf63892
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983516761) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147ed4fa00747d1e3a3e8a7be8a1d14fd8c0018000), (unpackWindows 4 3 5 0x1e278a40038000), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983546692) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983516761) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 10277411297
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc3e033ccf23ccbf32f3cbcfd0304cfd3f30030f0c03ccff30332
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
