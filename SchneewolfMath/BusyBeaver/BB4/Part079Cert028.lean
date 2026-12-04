import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2020M : Machine 4 := unpackMachine4 16728711207
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeda8af2bb93b6b2bcaee4ed58002ba1000e2bc30d4003caf0c356d5d795e500000000228100000000401ab400001006d5c015e5000004310281
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeda8af07633b6b2bc1d8ced58000403000e0009a5c003c31069701da015e0b8076de18ac200018814e08076800058a00017862078076de57856
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0c5e5700af2bc8579431095e02bc00010000), (unpackWindows 5 3 5 0x1db501da76ac0038000), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 16728735207
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d000c4f031fc0c4f0c000003c0000c303f0c0
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3c33bf0cefc00c00f23ccf7f33d3c0c830ce
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 16728743207
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f13c3c7f0f10cfc7f03103cc4003100003c0003c0c430f1
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3d3fcf4f33dfccf40f3dfc0f4033d3ffc7fff13c0f4333d
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce0cf3830ce3c33bf0ce3cfc8fff23c0c800f2033cbf00e
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffc303f0fcfff0ff3ff3bffcefcf380fce0ff3bf003
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 16728751207
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c8333d3ccf7f33d3c0c7f03100003c000000c4033d
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff0030c0fcf03f0c338f0ce0c3c8f0f2fc3cbf0ce
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 2) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 16728783207
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf2bbaed4000565789d3b56000aa84003baeebb50000ebc4a040004af128100000000401ab4000010000000008a040005dd789d
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf2bc5a5ced58000403000e0009a5c003baf169701da01564b8076ddd774600000114e080005e2538201da0001628076d657746
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 950741941) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2bddd700aa2aca578baf195dcebb80010000), (unpackWindows 4 3 5 0x1da76ac0038000), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 2) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 950741941) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 16728791207
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2003c8f0f23c0c8f33dfccf7f03200cf7f03100cc4003100003c0003c0c4333d
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfff33f0c0fffccefc00ff03f0f33bf0ce0333830ce3f3cbfcf23c338fcce
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 16731847247
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f31c0c4c31f0c700ccc333000003000c300031
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23ccbf3203cbc320ccb03203c403230cb332
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cecc38f0efc38c0ef03800e0fcb3f2c03830e
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccff30ffc3f3cfff03330fc03f338c033c0fcc3
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 16735047207
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf032003c830f23c0c7f03100003c000000c4f032
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0c0fcf03f3c33bf0cefc00ff03f
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 16741447327
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff3fbc0303fbc3203c8cfe30c7c0c00c400c00030003033c31
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 16741447527
noncomputable def c2029tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaae229b76f2ab8dfeddbcaae2d6b76f2ab8cdaddbcaae3f6b76f00007effb9c00013dfee700005ff710000000000402ab400001000001bfdc40007ab77fbac
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5f36b5bb1717fdad6ec5c5f3dfdb7007a8053de45c5ed6b5bb00038a7bfd45c5ffbfdb70f55fdbbfc43d56d6eff10f55cdbbfc4000fbfdff51717b77f6dc
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935861730748) c2029tll c2029tlr
noncomputable def c2029trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1eb7fdd62807aeff758a00000114e080005c4538201ea000162800000022810001fb88a0571780536ec5c5f7fb5bb1717efed6ec3d72000a7d0f558002ea1
noncomputable def c2029trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d56ddfe37cf55cf7f8df000e000aa5c003fee2a973d57fbfe37eab8fdbb7feaae229edffaab8b5bb7feaae37fddffaab8eff77feaae336edff8f558000403
noncomputable def c2029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883727534) c2029trl c2029trr
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586867132140) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x13dfdbbffeff14f7f6ee6ddb5bbdfef7fdc029efedbfda29b7ed6cdad6b5bfb880010000), (unpackWindows 5 3 5 0xf5aae27aac0038000), c2029t⟩
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tll.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tlr.values = true := by
  decide +kernel
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935861730748) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029trl_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029trl.values = true := by
  decide +kernel
theorem c2029trr_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029trr.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883727534) c2029trl c2029trr (by decide +kernel) c2029trl_closed c2029trr_closed
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 2) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586867132140) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 16744783207
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f7c310fc4031000300030c4c3d
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffffbc0330fc0fe33f83f2f0c80f2f0fbcfe
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 16757447227
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3333cc3cf33c3ccc0f30c3cc0cf33c0ccc0330c0ccc00300000f0000000c0033003cc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303ffc00c303f3c3f830fecc3fbf0fe303c800f2c03cbf031c00c4f0313c0cbc0f2
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 16757447287
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3003ccc0f30c3ccc0330c0cc00003c00000333c0cc
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0323c0c7f0310c0c80031ccf30f3ccfcf330031
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe0c3fb30fe3c3f8303ec03c8c0f2f03cb303e
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303fc303ffc00c003fc00ff303f
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 16757447327
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62422813c56000ae862b70af56608adccbd5980000000228100017ae24700038af5c44000000004022b4000010000015c48400003b2f5c44
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c577ae1d2cf158000403000e000a25c003e24289701e35c496280788057aae00000114e08000484538201e20001628078d597aae
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036662787001) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5c559700aecbd457ad712bd5989080010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036662787001) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 16757447367
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe3cfbf3e03fbff2f0f80f23ccbf32f3c833e
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfcfc3ff0ccc3f00ff03f30cc3f
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16757447387
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333cccc03330cc3330c00f03300000300003033c0
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cf30fccff33c31
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0333fbcfefffbc3efcf8ff233cbcf2ffc80fe
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3fff0cc3f3c0ff03f30fc3f
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 16757447467
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fff0fefc00c30fe3c0c800f23c3f8f031fcff000310cff00000f000003fc3cff3f031
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 16757447487
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0313c0c800313cff3f3fc3c0c7f0fc00ff030fc00003c0003c3f033fc
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0c0fcf03f0c3fcf0fefc3fbf03e003c8f03e0c3fbf003
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 16757447527
noncomputable def c2038tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff003fc0cff0f0fc00003c00003f03f0fc
noncomputable def c2038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc4f031fc0c7fffc03ff03ffc3fff00031
noncomputable def c2038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2038tll c2038tlr
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffc303fffffbf0030fcfff0fe0c3f8f0fe3ffc800f2033c8f3f2fc0fbf3fe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2038t⟩
theorem c2038tll_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tll.values = true := by
  decide +kernel
theorem c2038tlr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tlr.values = true := by
  decide +kernel
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2038tll c2038tlr (by decide +kernel) c2038tll_closed c2038tlr_closed
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 16757447567
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcccf30fc33f03c0cf033000003000c30303c
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8f31fcc7c3230c7c313ff3ffc00c4331
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ffbc3efcf8ff2f3c83f2ffc80fe
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3ffc0fcc3ff0cf3f
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 16757447587
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcccf00fcc3f03c0cf033000003000c30303c
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cff0ffcfff3c31
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ccc33ffbffef00c0fe33fbc3ef3cbff2fcfbcfe
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3ff3fc3ff30ffc3f0f0cfc3ff0cf3f
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 16760663207
noncomputable def c2041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100343f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff37c32f3343cd03370cd33373cd
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2041tll c2041tlr
noncomputable def c2041trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c2041trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3fcff8ffefffbc3f
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tll.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tlr.values = true := by
  decide +kernel
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041trl.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041trr.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 16760671207
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8fcdff37ccdffc4ccd0f343f133c7cf130c4000c000031f0c4ff1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccfffffb3fe3ffbc03f3fb0fe33fbc3e0fcb03e03f83fe
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 16760679207
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233cbfcd30cb3cdf3343cd3f37c32
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2043tll c2043tlr
noncomputable def c2043trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f83fecff80fec3f8c3e3fcbff2f0f8cfe
noncomputable def c2043trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f00ff03ff0fccff
noncomputable def c2043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2043trl c2043trr
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043trl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043trl.values = true := by
  decide +kernel
theorem c2043trr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043trr.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2043trl c2043trr (by decide +kernel) c2043trl_closed c2043trr_closed
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16760711207
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e080038a6fa35000efa468d4003c691a350000fa3ca04000468f28100000000401ab4000010000000008a04ed580029a1
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1a3da5ced58000403000e0009a5c003be8f69701da014deb8076cdf48be01da00016280004df479e000148d1e78076d2348be
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85873538) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291a4df400a71a45f48c68f7d1e29bc0010000), (unpackWindows 4 3 5 0x1da76ac0038000), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85873538) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 16760719207
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cdfc0c40f313c334003100003c00000f00f031
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2003c8f0f2fc3c8f0320cf34f3cdfcf37f032
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2045tll c2045tlr
noncomputable def c2045trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffc3fbf00303c0c30fe3cfcbf3f2fc0f8f0fe
noncomputable def c2045trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff3fcffff3f3c3fc0f3f0ccfcf33ffccfc3f3f
noncomputable def c2045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2045trl c2045trr
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045trl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trl.values = true := by
  decide +kernel
theorem c2045trr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trr.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2045trl c2045trr (by decide +kernel) c2045trl_closed c2045trr_closed
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 16760743207
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7c310fc4031000300030c7c3d
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3f03f8cfe03c83f2f0fbcfe
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16760751207
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff7c310fc4031000300030c4cfd
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3f33fbcfe0fcbc3e03f8ffe
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 16760759207
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8ffdf3f43fdfff7c310fc4031000300030c4cfd
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00ccfef0f80fef3f8c3f
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 16760783207
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd30c7c31000300000c43f1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3f03f8cfe03c83f2f0fbcfe
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 16760791207
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff7c310fc4031000300030c4cfd
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffffbc0330ffcfe0ff80fe0fcbc3e33f8ffe
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 16763847207
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c80f20fc8c31000300000c7c31
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff00cc3f33fcffe33fbcfe0ffbffe
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 16767047207
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffc303ffc3fbf00300ffc30fe3c0c800f23c0c40000f00000031fc0c4f0fe
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 17045447227
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33130c7c31fc3030c3c3003130300c0c3003000003000cc03c0c
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3ff30fc03fc0cc3f333bcf2033bf32fcc7c3203cbcce
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 17055047227
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32fcc7c32f0c403130c4f313c30c0cf0333000003000c303f0c
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcc330fc33f0c0fccef00c0ce33cbcf2333bf03
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 17077447227
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0030c0fc00f23c0c4f0320c3f800cc00f30000c00003c0003c0300031
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 2) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 17087047227
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0ccc030c000030000c033c0
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbf3130c7c313cc7c32
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f3f8ffefcf80fe33fbffe
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f30ffc3f3cfccff
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 17026263287
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c70310034c0c0000c00f003c0c
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330ffcf2f0c80f233cb003
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 17026279287
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00fc0303cbc0df0c80030037c0c00c7c000000c003030c0d
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 17026295287
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003f00c0f2f037c32000c00df03003100300003003c003030c0d
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 17026303287
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f03cbc0df0cb0030037c0c00c7c000000c003030c0d
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 17026319287
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c400d3034c0c0000c00f003c0c
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ff003f0c80f2000fc03
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 17026335287
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f03cbc3df0cb00300f7c0c00c7c000000c003030c3d
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 17026351287
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00fc03f0cbc3d30c80f200f7c0c00c7c000000c003030c3d
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 17026359287
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c0c00c400c0000c00f000c0c
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc03f00c003f0f7c3203cb003
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 17026375287
noncomputable def c2065tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ae3465e4b22b8d19792c7ca200524b2328801492c01df465e4b1eb8801492c8ae200524b00005d9791c00000000400000519791c01de00224b0128801492c
noncomputable def c2065tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae2005192012880146488ca3765e4b007780146487ae200519222b8dd9792c04a3765e4b0077dd9792c7ca3465e4b2328d19792c7ae3765e4b1f28dd9792c
noncomputable def c2065tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79676668204) c2065tlll c2065tllr
noncomputable def c2065tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ae3765d9222b8dd976488ca3465d9200005d9764801df765d9222b8d19764804a3465d920077d1976488ca2005192000051976487ae3465d921f28d197648
noncomputable def c2065tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9028cbc53be40a32f14ef5828cbc55c560a32f16515828cbc50000cbb0a04003828cbbd7ca3765d922328dd9764800000008a04003b2ecbbd
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79689250376) c2065tlrl c2065tlrr
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141175498312) c2065tll c2065tlr
noncomputable def c2065trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de0001629eb880145b29464cbb2f14000004538200017614e0800932ecbc53be4cbb2f15715b2ecbc594640a32f14ef5b2ecbc59456cbb2f1571932ecbc5
noncomputable def c2065trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ae3765d6ca2b8dd975b27ca3465d6ca328d1975b201df765d6c9eb8d1975b28ae3465d6ca32880145b204a200516c9f2880145b201df465d6c8128d1975b2
noncomputable def c2065trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988634034) c2065trll c2065trlr
noncomputable def c2065trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd60a3237d715828c8df9456000294d7190000a539464000294c003b2ec7973be4000288cef580004037ca3765d6ca328dd975b2000e0009e5d7158000a53
noncomputable def c2065trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x171932ec8df9464cbb237e515b2ec8df0024cbb237cef932ec8df94640a3237cef5b2ec8df00240a3237cef9028c8df5c640a3237d715b2ec8df
noncomputable def c2065trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548394674399) c2065trrl c2065trrr
noncomputable def c2065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79689250226) c2065trl c2065trr
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1587261524933) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765e8cb801465d80a300010000), (unpackWindows 15 3 5 0x128c97191df200251945f2882518ae2f5c4077ca2b5c5677ac0038000), c2065t⟩
theorem c2065tlll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlll.values = true := by
  decide +kernel
theorem c2065tllr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tllr.values = true := by
  decide +kernel
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79676668204) c2065tlll c2065tllr (by decide +kernel) c2065tlll_closed c2065tllr_closed
theorem c2065tlrl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlrl.values = true := by
  decide +kernel
theorem c2065tlrr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlrr.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79689250376) c2065tlrl c2065tlrr (by decide +kernel) c2065tlrl_closed c2065tlrr_closed
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141175498312) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065trll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trll.values = true := by
  decide +kernel
theorem c2065trlr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trlr.values = true := by
  decide +kernel
theorem c2065trl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988634034) c2065trll c2065trlr (by decide +kernel) c2065trll_closed c2065trlr_closed
theorem c2065trrl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trrl.values = true := by
  decide +kernel
theorem c2065trrr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trrr.values = true := by
  decide +kernel
theorem c2065trr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548394674399) c2065trrl c2065trrr (by decide +kernel) c2065trrl_closed c2065trrr_closed
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79689250226) c2065trl c2065trr (by decide +kernel) c2065trl_closed c2065trr_closed
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1587261524933) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 17026247327
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0c80f2f00fc0c000000c3030031
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 17026263347
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33cbc3203cbcf230370310037c0c0000c0c00c7c0d
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 17026279347
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00fc0303cbc0df0c80030037c0c00c7c000000c003030c0d
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 17026295347
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3ff037c3203c80310034c0c000000cf030c0d
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 17026303347
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ffc0df0c80f200c400d0000c0cf030c0d
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 17026319347
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f000fc3203cbc03f03400d3037c0c0000c0c00c4c32
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 17026335347
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330ffc3230f7c3d03cbc0c00c7c000000c00303003d
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 17026351347
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f30cbc3203c803d30f7c0c0000c0c00c7c3d
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 17026359347
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fc0f2f0f7c32300c03100f4c0c000000cf030c3d
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 17026375347
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0cc7ccc00c403d0330f0cfc30c0c00000c0f030ccc
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fc0f2f3cbc323cf7f3dfccbc03
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 17045447367
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff03800e3038c03f0c803100c8c0c000000cf0300f2
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 17055047367
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f000cc0ef03bc0303c8c32f0cbc0c0000c0c00c400e
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 17077447367
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00000c00033c0c
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83313333ccc00c4032
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2078tll c2078tlr
noncomputable def c2078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cf3efcfbc3ef3c803e30f833e
noncomputable def c2078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc33c0ff03330cc3f
noncomputable def c2078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2078trl c2078trr
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078trl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trl.values = true := by
  decide +kernel
theorem c2078trr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trr.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2078trl c2078trr (by decide +kernel) c2078trl_closed c2078trr_closed
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 17087047367
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f80f2f0cbf32f3c8f0cfc30c0c0000300f030031
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fff3ff0fcf3f03fc0c3f30fc033cfbf3efc0cc3f
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 17026247387
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f2f00c03f00c4c320000c0cf033c32
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 17026279427
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00fc0303cbc0df0c80030037c3c00c7c000000c0030f0c0d
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 17026295427
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff0c8c0df0340f200c4c3cf0f3c000000c0000f000d
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 17026303427
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3ff037c3203c80310034c3c0003c00f0f0c0d
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 17026319427
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00fc3203c803ff0340313034c3c0003c00f0f0c32
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 17026375427
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3ff0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 17045447447
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000030030f033c
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbff133c7cf13fc7c32
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff3bccef03bf0e33383ce
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff30ffc330fcf3f
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 17055047447
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc3203c80310000c3cf0f3c31
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f333bccef00fc3f
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 17087047447
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30ffcfef00c3ff03cbc31f0cbc3c0000c3c00c4cfe
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
