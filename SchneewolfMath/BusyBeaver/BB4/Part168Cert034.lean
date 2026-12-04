import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2019M : Machine 4 := unpackMachine4 905037557
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30ccc0effc700d30c8cce
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1033037557
noncomputable def c2020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33133cc4c03130ff0cffc330c430fc333f000fc000c00cf0303f03cfc
noncomputable def c2020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c37c0cd30c37c30d33c37c00d330343ff100fc433f130037cc0d
noncomputable def c2020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2020tll c2020tlr
noncomputable def c2020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0f03b33f2cc3cb3cf2cffcb3c32ccccbcfcd00f37c3cdcc0cb3f32
noncomputable def c2020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff330f0ccfc333ccccffce0c0ccfcce3c3383cce3cf38f033
noncomputable def c2020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2020trl c2020trr
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2020t⟩
theorem c2020tll_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tll.values = true := by
  decide +kernel
theorem c2020tlr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tlr.values = true := by
  decide +kernel
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2020tll c2020tlr (by decide +kernel) c2020tll_closed c2020tlr_closed
theorem c2020trl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020trl.values = true := by
  decide +kernel
theorem c2020trr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020trr.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2020trl c2020trr (by decide +kernel) c2020trl_closed c2020trr_closed
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1161037557
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff130cc400f10cfc4c3fc300c4c0fc000c003f0333f0cc31
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd33334c30df0c34c0cd33037cc0d30037c00d03034030d
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3380cce0f03800ce0c33b30f2cf3cb3332cc0cb3c32003c8300e
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33333cccc0c330f0ccfc33000cc30333f33833ce3cf38f033
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 73077557
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f038ccef338c323fc7ff1c0f4c0e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 137077557
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cccef338c32ffc703d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 265077557
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cccec0f4c32303bcce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 393077557
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf103f30fc00c003cc0f3031
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fc0e333bccec0f4c32cfc4ff1ffc4c0e
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 457077557
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cccef338c32ffc403dc0f4c0e
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 521077557
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033038ccef33800effc703d30cb00e
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 905077557
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30ccc0effc703d30c8cce
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1033077557
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef338c32ffc703d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1161077557
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c338ccef338c0e00f703d30c80ce
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 73117557
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303c03f00f1
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cccef338cc330c8c0e3fc7ff1c0f7c0e
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 137117557
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fcce330cc0effc703d30c8cce
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 201117557
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3333bcce330f00effc703d30c8c0e
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 393117557
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3281000aa00000281ed3b4000002812e72ed467a8f4ce72ebe9ba8f40172ed467a8f4ce72ed467a8f40172ebe9ba8f47769d002fa8e4000aabe9ba8f4ed3b400007894000000000018000000d4668180000aa0000789400005002fa8e42e72ebe9ba8f4
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xcbbb4002fa6c5ce7398cf51cb92abb4002fa6c5017398cf51cb9ce739d3751cb9000b98cf51cb92e7398cf51cb901739d3751cb900005d3751ca9000b9d3751cb9000aabea33ea10000005f519950172e00000b9da772e00000b9d00005000f1ca92e739d3751cb9
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2362454657) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb9be9ba746000b900007746ed3b9000077462e5dd002faa36000050000050e00005d466850ece5dd002faa360154500000382cbbb400017ee9cbbb405f519f52e72ebea33ee90172e05f4dee92e72e05f4dee9ce72e05f4dee9ce72ebea33ee9a768500000382
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce5ddbea33d53ce5dd05f4dd532e5ddbea33d530155d05f4dd53000b900017d3bed3b900017d3b2e5dd05f4dd537769d00000a5e0155d05f51a4ece5dd05f51a4e2e739d467a7462e739be9ba746ce739be9ba74601739d467a746ce739d467a74600000bea33403
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25536778446662) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2100741519908049) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x2fad467abe9ba00017bea3305f5105f4dd46680000700000), (unpackWindows 17 4 5 0x7769dce5dd2e5dd0155ded3b9ce7392e73901739000b9ed3b4cbbb4ce72e2e72e0172e000aa0000500000), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2362454657) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25536778446662) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2100741519908049) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 521117557
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00fcc3f30f1
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cccef338cc3cc38f0e30c8c0e0c3bf0e
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 841117557
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfcce33cfc0ec0f4c323038cce
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 1033117557
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d303f400f10cfc40ff10cff00ffc000c00ff0303f0c031
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce3c3cc33f30c038f0ce03ff4cffdcc0c833ce
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 1161117557
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff40ffdf00f4c0fd00ff400f10cfc4c0fc000c00ff0300c40ff1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce3c3cc33f33c33833cecc0c80ff20c0380fce
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 1288997577
noncomputable def c2039tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff033fc3cff00ffc3c3f003fc303f0000c003f030fc30ff0
noncomputable def c2039tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff303fc03ff30ffc303f3c0fc000f000fcc03f003fc
noncomputable def c2039tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2039tlll c2039tllr
noncomputable def c2039tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff10ffc40ff1c3fc4cff1300c400f1cfff0fffcffff300f1
noncomputable def c2039tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcd33f34c3cdf0f340fcdf033403cd3ffc7fff13033703cd
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2039tlrl c2039tlrr
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2039tll c2039tlr
noncomputable def c2039trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f200fcb03f2fff3730320ff373fcd3ff3400f2
noncomputable def c2039trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2fffcbcff20ffcb3ff203fcb0ff2ccfc8f3f2fcfc8cff2
noncomputable def c2039trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2039trll c2039trlr
noncomputable def c2039trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce3ff38cfcef3f383fcefcf380fce0cf3b33ce3cf3b0fce
noncomputable def c2039trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3fc3cf03f3f0fcf00f3f03cfc003c00cfc033cc3cf
noncomputable def c2039trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c2039trrl c2039trrr
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2039t⟩
theorem c2039tlll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlll.values = true := by
  decide +kernel
theorem c2039tllr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tllr.values = true := by
  decide +kernel
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2039tlll c2039tllr (by decide +kernel) c2039tlll_closed c2039tllr_closed
theorem c2039tlrl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlrl.values = true := by
  decide +kernel
theorem c2039tlrr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlrr.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2039tlrl c2039tlrr (by decide +kernel) c2039tlrl_closed c2039tlrr_closed
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trll.values = true := by
  decide +kernel
theorem c2039trlr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trlr.values = true := by
  decide +kernel
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2039trll c2039trlr (by decide +kernel) c2039trll_closed c2039trlr_closed
theorem c2039trrl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trrl.values = true := by
  decide +kernel
theorem c2039trrr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trrr.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c2039trrl c2039trrr (by decide +kernel) c2039trrl_closed c2039trrr_closed
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 8968997577
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd03fc4cf31003c4c0cd300c40ffc33ff0c0fc000c00ff030ff0c331
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f000f0cf383fcec033c3ff2cffcb33f2cc3c833f203fc8300e
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 16648997577
noncomputable def c2041tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf58c0001df648202c77d36d60850f1df4db582d63000077d9000001d1751140000000000c0000007511c3000052000074451480b1df4db58
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50f580007311608207d36e02d14851f4db80f485207d36e02d000000003140400004470c501005211751507548207d36e02d
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1408749274369) c2041tll c2041tlr
noncomputable def c2041trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50f5801df4cc8000500745d2280b5801df4cc800050000080e1481400001c096319000007020000117511c0800057511c80e
noncomputable def c2041trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8208077d32dbc85201df4cb6f5208077d32dbcf58c0000191f8202c01df5938850f007456762d6300000647c52141d174f47
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360687066404430) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 566068099796093) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x77c745d1df4d175100745d4470001c0000), (unpackWindows 14 3 6 0x8208148202148143d680b5852142143cf58c2d632080b5202c0148000140000), c2041t⟩
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  decide +kernel
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1408749274369) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trl.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trr.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360687066404430) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 566068099796093) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 23048997577
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303230f340ff1303340fcd300c4c0fc03ff00ff0000c033f00ffc000f1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ffc00ff00ffc0ffc300e0cf380ff230fc833f233fc83fce
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 73037577
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc303f0cff0f3fc3c0fcf0fc003f030fc0c0f0000c3c030f03c00ff0
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cdf0034c0cd3ffc40ff10ffc7fff13cfc7f0f10cfc400f1300c7c0313c3c7f3f1
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ce3c33bf0ce0c03bf3f203fcbf00e0cfcbcfcdcc0c80fcd30f37c3cd33f34f3f2
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0fff0303c0cf303fcc0c3f03fc00fffce3c00c3fcefcf380fce3ff383303
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 137037577
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4c031003c40ffc000c00ff0303f0cffc
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8cfcdcc0c8c0cd03fc4cff130034c3cd
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2044tll c2044tlr
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0f3003cff3830030cc0f33cecc33833ce0c0380ff20ffcb3ff2cc0383fce
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 201037577
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34c0cd003c40ff130f34c0fc03ff00ff0000c033f00ffc0c031
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030cf383fce0cc0c0ff233fc8c3f2303c803f20cfc8300e
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 393037577
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc333f0c3fc03ff00c3c000c003f003fc0c0fc
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd3333400f1330c4c33133cc40ff1
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3cb3cf20cfcb3f32cc0cb3c32cccc800f2
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c3fce0cc0c3c0e0ffcb3ff20c03833ce
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 457037577
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c40ffc33ff00031303f0ccfc000c00ff0003f0c3fc
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f340ff130cc4cf31003c40c0d
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcb3cf200fc833f2ccccb3f32cc0c83c32cf0cb30f2
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030ff3800030cc0c3c0e0ffcb3ff20c03833ce
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 521037577
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30334c3cd03cc400f103fc40ffc300c4c0fc000c00ff000ff00331
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c0c0e0cf383fce03fc83ff2cc0c830f20cfc8300e
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 777037577
noncomputable def c2049tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c400f1300c4fffcffff3c03103ff0f0fcfc3f0c0fc000c00ff0f03f03ffc
noncomputable def c2049tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f37c3cdf0337c00d3033403cd3ffc40ff10ffc4f3f1fc3c433f1fcfc7fff1
noncomputable def c2049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2049tll c2049tlr
noncomputable def c2049trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf38f3ce3c338300efc03bf0cefcfc833f23cfcb303233f37cfcdfc0c80ff2
noncomputable def c2049trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc0f333cccff3330fcccf033fc0ccffce03f383fcefff383333
noncomputable def c2049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2049trl c2049trr
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2049t⟩
theorem c2049tll_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tll.values = true := by
  decide +kernel
theorem c2049tlr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tlr.values = true := by
  decide +kernel
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2049tll c2049tlr (by decide +kernel) c2049tll_closed c2049tlr_closed
theorem c2049trl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trl.values = true := by
  decide +kernel
theorem c2049trr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049trr.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2049trl c2049trr (by decide +kernel) c2049trl_closed c2049trr_closed
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 841037577
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd00f340ff130334c3cd300c40ffc0fff0c0fc000c00ff00cff000f1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330fccc3fce0cf380fce0cccc3ff23ffc8f3f23c3c833f203fc8300e
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 1033037577
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc33ce0ff3833330cfc80ff233f37303200fc8300e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 1097037577
noncomputable def c2052tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f133ff0c3fc03ff0c0fc000c00ff0333f0c031
noncomputable def c2052tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332cc0cb3c3230f340ccd33334cfcd00334c30d33c34c00d03fc4cff133034c0cd
noncomputable def c2052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2052tll c2052tlr
noncomputable def c2052trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0eccc383f0ecf03b300e0f038330ecffc80ff20ffc833f2cc3cb3cf2ccfc8300e
noncomputable def c2052trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf33cecf33833ce0ff383c33
noncomputable def c2052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2052trl c2052trr
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2052t⟩
theorem c2052tll_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tll.values = true := by
  decide +kernel
theorem c2052tlr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tlr.values = true := by
  decide +kernel
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2052tll c2052tlr (by decide +kernel) c2052tll_closed c2052tlr_closed
theorem c2052trl_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trl.values = true := by
  decide +kernel
theorem c2052trr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052trr.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2052trl c2052trr (by decide +kernel) c2052trl_closed c2052trr_closed
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 1161037577
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40ffc33ff0c031303f0ccfc000c003f003fc0c3fc
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f34030d33cc400f103fc40f0d
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2cf3c833f2ccfc800f2cf0cb3332cfccb30f2
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330ff380c330cccc0ccecffc8300e0f03833ce
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1289077577
noncomputable def c2054tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0300f03ff0cffc0fff0c3fc0cff0000c0c03003fc3cff0
noncomputable def c2054tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffccfff30ffc33ff3cffc30ff3c3fcf03f003fcc0ff00ffc
noncomputable def c2054tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2054tlll c2054tllr
noncomputable def c2054tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1f3fc730f103fc70ff1003c700f1ffff0c031f00c430f1
noncomputable def c2054tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff703fd30ff7c3fd303f7c0fdcffc4fff1fffc403fd
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2054tlrl c2054tlrr
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2054tll c2054tlr
noncomputable def c2054trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfcb30320c3cb30f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2054trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e3c03b3ff23ffcbfff233fcbcff2fcfc80ff2c3fc83ff2
noncomputable def c2054trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2054trll c2054trlr
noncomputable def c2054trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcefff3bcfce0ff3b3fce03f3b0fceccf38f3cefcf38cfce
noncomputable def c2054trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfccf3cf3cf0c33f30cf0cf3ff3cf
noncomputable def c2054trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2054trrl c2054trrr
noncomputable def c2054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2054trl c2054trr
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2054t⟩
theorem c2054tlll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlll.values = true := by
  decide +kernel
theorem c2054tllr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tllr.values = true := by
  decide +kernel
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2054tlll c2054tllr (by decide +kernel) c2054tlll_closed c2054tllr_closed
theorem c2054tlrl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlrl.values = true := by
  decide +kernel
theorem c2054tlrr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlrr.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2054tlrl c2054tlrr (by decide +kernel) c2054tlrl_closed c2054tlrr_closed
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054trll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trll.values = true := by
  decide +kernel
theorem c2054trlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trlr.values = true := by
  decide +kernel
theorem c2054trl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2054trll c2054trlr (by decide +kernel) c2054trll_closed c2054trlr_closed
theorem c2054trrl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trrl.values = true := by
  decide +kernel
theorem c2054trrr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trrr.values = true := by
  decide +kernel
theorem c2054trr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2054trrl c2054trrr (by decide +kernel) c2054trrl_closed c2054trrr_closed
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2054trl c2054trr (by decide +kernel) c2054trl_closed c2054trr_closed
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 3849077577
noncomputable def c2055tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d668007ee055a678efaa1d699e3bea8559a001fb826ab0007894000000006000006e271800150001e2500001e3b894
noncomputable def c2055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ab477d9cdabac03f66d66ab00076c5abac001db140544771a9d9aac0000a0400000032810001138ca066ab00fd9b5
noncomputable def c2055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c2055tll c2055tlr
noncomputable def c2055trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3500f1dda000bb89d03ad350000b1e000a03c768800047713822a0a0000e095628000382b3700000e08002800040e
noncomputable def c2055trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75a678ed5ddd69800757755a678ed5dca8a9e3b747455c03c6db95668000c1f759a000307d5698007577
noncomputable def c2055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3106604522350) c2055trl c2055trr
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949375318477) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1dc77101e3b89c0038000), (unpackWindows 12 3 5 0xabad3558a8abad355a68ab9d66aacdb4d402a00028000), c2055t⟩
theorem c2055tll_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tll.values = true := by
  decide +kernel
theorem c2055tlr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tlr.values = true := by
  decide +kernel
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c2055tll c2055tlr (by decide +kernel) c2055tll_closed c2055tlr_closed
theorem c2055trl_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trl.values = true := by
  decide +kernel
theorem c2055trr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055trr.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3106604522350) c2055trl c2055trr (by decide +kernel) c2055trl_closed c2055trr_closed
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949375318477) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 7689077577
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fc03ff0c0fc333f003fc330f0c33c000c00ff0300f0cf3c
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0c8c0fd333f4c3fd33cc400f1300c4cc3130cc40ff1
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff2cffc833f2ccfc80ff2cc3c83cf2ccccb3f320c3cb3cf2
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f3f0fcc33f3ccfcc03f3c0f0f03833ce0ff3b330f
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 10249077577
noncomputable def c2057tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc50151484745f758216140001d184005200000140400001d17d1140000000000c0000007d11c300005200007445085211d17dd60
noncomputable def c2057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2145117dd4e161614000021691485117dd4e1452141d17e1390052117d15c7485141d17e12951450745f84a548580001cd45
noncomputable def c2057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148241153) c2057tll c2057tlr
noncomputable def c2057trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x851445f2944e0001401d17c894858000694361485117ca513800050000080e1481400001c098521000007020000117d11c0800057d11c80e
noncomputable def c2057trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5144c745f29dc52171d17ce472144c745f29dd45210074587e5216001d17d48014845f3945e2148401d161fa160d00001a1f
noncomputable def c2057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357428351898702) c2057trl c2057trr
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357428352209797) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1d17d17d100745f4470001c0000), (unpackWindows 10 3 6 0x514848521521621614514508514148500148000140000), c2057t⟩
theorem c2057tll_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tll.values = true := by
  decide +kernel
theorem c2057tlr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tlr.values = true := by
  decide +kernel
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148241153) c2057tll c2057tlr (by decide +kernel) c2057tll_closed c2057tlr_closed
theorem c2057trl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trl.values = true := by
  decide +kernel
theorem c2057trr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057trr.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357428351898702) c2057trl c2057trr (by decide +kernel) c2057trl_closed c2057trr_closed
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357428352209797) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 16649077577
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b4800075ed8420001d7b690800075ed0150fcbe67400000032810000f38ca066da00075bd6d16001f7721058007ddca416001f77005400077940000000060000065e7180000077e5e500540000281
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa899df96bfa4160002e7db458000b9f44da03be999b4800fb82e9b6803ee0ba1058000b9f842003ee0b8002e5e740e000a03bf2880003f2f38282ee0000e0a8bb8000382000a000103a90800fb82e
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefcbf2f01df979c0038000), (unpackWindows 12 3 5 0x9b68544db485210842089b5b45d20b841602a00028000), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 20489077577
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff130ff00ffc000c00ff0303f0cffc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcfffc3fcecc0ff30ff0ffc8300ecc0c833f203fc833ce
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 21769077577
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff40ff1303f4c3fd03ff0c031000c00ff0303f000f1
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffcc0ff30ffccffc33ce0cfc80ff20c0383fce
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 73117577
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff130ff00ffc000c00ff0303f0cffc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c33ce0ff3833c303fc83ff233ff730320cfc8300e
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 137117577
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd003c40ff1303f40ffc000c00ff0303f0c031
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3fce0cf0c300ecc0c833f203fc833ce
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
