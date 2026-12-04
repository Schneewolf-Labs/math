import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2015M : Machine 4 := unpackMachine4 22828817397
noncomputable def c2015tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49a320124287935fa210a1e4d7e80000000c8069a5000795c000000006000001e4d1800008001e49004a1e4d7e8
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x242126be14400249af851012126be14494d0007549012079668949081e59a258420796689614d0007549
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568695333) c2015tll c2015tlr
noncomputable def c2015trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x242079352fa9a50000b9e012079352f8002000048e012803cb59490a00f2d65842803cb5940021e4d48e
noncomputable def c2015trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x841203cb2dc04480f2cb7241203cb2dc94d00f26ab01120000e0f4ab8000383000003c9a4e14d00f26ab
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269921989822) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269967480913) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e479340038000), (unpackWindows 11 3 5 0x10a6894d421424280252108121001214d280020000), c2015t⟩
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tll.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlr.values = true := by
  decide +kernel
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568695333) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trl.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trr.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269921989822) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269967480913) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 22828897397
noncomputable def c2016tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc4010000164431004000e5913568400464d59149f1f2993564527c65f39644d5a1197ca0001d66c00464759149f00000356443000000000000c0000001d6443000001000075891f2991d64527c
noncomputable def c2016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1f29900759f750046513567dd597ca3567596d2997d644d296597ca1d67596d0046401d67dd4465f0001ca592997c00072964465f45254e2900010759d64940004356759252997d149538a4465f59134a59
noncomputable def c2016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1160072721) c2016tll c2016tlr
noncomputable def c2016trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x465f0075912b2997c01d644adf29b0000070365f39645285580109000007030000001d6444d97ca1d645b3665f28d5916cd800043564490e000100000243800041d64490e65f2800006c78000e5914a156
noncomputable def c2016trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x116452559d97ca591495677ce847591352c03a135644d4b7ce84d591352c010944d59d477ca6d1356751c010900759d471197d135644eca65f44d5913b7ca6c01d6751c03a11d644d4b
noncomputable def c2016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154847035) c2016trl c2016trr
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548215075479413) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x44d5801d659148d5911d645644d0001c0000), (unpackWindows 9 3 6 0xa65f1197df2990046597ce0003997ca000100000), c2016t⟩
theorem c2016tll_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tll.values = true := by
  decide +kernel
theorem c2016tlr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tlr.values = true := by
  decide +kernel
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1160072721) c2016tll c2016tlr (by decide +kernel) c2016tll_closed c2016tlr_closed
theorem c2016trl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trl.values = true := by
  decide +kernel
theorem c2016trr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016trr.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154847035) c2016trl c2016trr (by decide +kernel) c2016trl_closed c2016trr_closed
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548215075479413) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 1068849437
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf30cfbfcd00f8c330f34ccdf337ffc0ff0ffc0304fcd
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 1069177437
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0cc030d0c3340302003f00c01000c0f0300c0f000c1
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 1069337437
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf830330c3340302003080c0100304303c000c0f030003f0030d
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1069817437
noncomputable def c2020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2020tll c2020tlr
noncomputable def c2020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e000830200f8c33
noncomputable def c2020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2020trl c2020trr
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tll_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tll.values = true := by
  decide +kernel
theorem c2020tlr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tlr.values = true := by
  decide +kernel
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2020tll c2020tlr (by decide +kernel) c2020tll_closed c2020tlr_closed
theorem c2020trl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020trl.values = true := by
  decide +kernel
theorem c2020trr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020trr.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2020trl c2020trr (by decide +kernel) c2020trl_closed c2020trr_closed
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1070777437
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c3040c010f0073c01cc0f000fc000c0f0300c0f0c0fc
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc003e300f83033cc334033200c34c30d0c334c332
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 1070937437
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x31e352a0f58f78d4a83d0000a8418c4000000320100003529844000421063163de001e691ef98000a9c0008001e691f3a80001800000000060093a800018001260002a71ef780079a4
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7c21083d000801a95340c7c21083d7bdea8420f4006421083d63df08420f40062a1083d031ea8420f58f7a95083d0018a5420f40c7a95083d7bdea5420f58f7aa1083d
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036014141) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63de3529f09ef78d4a7c27bde01a9ea8006006a7aa63de01a9ea80c78d4a7c2031e000dea98f7800048e7bde0001239ef980035557bde01a9534049800355500080001239ef780037aa
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4480003837bd20000e0d8f7c2107c200190841f080c7c2107c27bdf0841f080c7aa107c263dea841f09ef7a9507c2031ea541f098f7a9507c20018a841f09ef7aa107c2
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1653934018) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715705652557) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1084150829501a9401a80018000), (unpackWindows 8 3 5 0x7be6024def7b1ef031e00300020000), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036014141) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1653934018) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715705652557) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 1071097437
noncomputable def c2023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2023tll c2023tlr
noncomputable def c2023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e00c833200f8c33
noncomputable def c2023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2023trl c2023trr
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tll_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tll.values = true := by
  decide +kernel
theorem c2023tlr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tlr.values = true := by
  decide +kernel
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2023tll c2023tlr (by decide +kernel) c2023tll_closed c2023tlr_closed
theorem c2023trl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trl.values = true := by
  decide +kernel
theorem c2023trr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023trr.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2023trl c2023trr (by decide +kernel) c2023trl_closed c2023trr_closed
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 1071577437
noncomputable def c2024tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2024tll c2024tlr
noncomputable def c2024trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c2024trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e00c833200f8c33
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tll.values = true := by
  decide +kernel
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlr.values = true := by
  decide +kernel
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trl.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trr.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 1071737437
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010304ffc33f3cfc0ff3ffc
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff37f0df03430d3c34ccd
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03c83f200f8c33
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 1068865437
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cc33e3337ccd00f8f3e
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 3628873437
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333403e30cc0fc00c3c3030f00c1
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 16428873437
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33fc0f8ccd00f8c33c3070fc0304c3c00c3c3003f0cc1
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1070337437
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cfcfdf0f4cfdc00bc0133f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1071457437
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040fcf007cf000c3c3033c0c3c
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8ffd33f7cfd0ff7ffd
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 1071937437
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300f8c3333cfcfd0307c3d33f7032
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 1068929437
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3f403e0304ffcfff0cfdf3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 3628937437
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff073fc10c30730c103f0400fc303f0303c000c0f030cc0f000c1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf30ff83033cc0cc003e300f803fd0c3f730fd30ff403fe
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 4908937437
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc10c3f400c103f043fc1cc0f000fc000c0f0300c0f0c0fc
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3033cc0cc30cf300f803fe00ff4c3fd000f8c3fe
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16428937437
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3fc003e0c3f403fd00ff800c103f04303c000c0f030003f0f03d
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 17708937437
noncomputable def c2036tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcd58c400057356318be2001e6900000003201000035ad845f198000b9c0008001e69233b80001800000000060093b800018001260002e718f880079a4
noncomputable def c2036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c5f5cd7314002006b5cd031ebcd7315f17af35cc5031f5cd73162f8e6b9abd031e35af31400666b9abd63e2b5e6af62f8ad79abd63e39ae6af5f178d6bcc5
noncomputable def c2036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1658297021) c2036tll c2036tlr
noncomputable def c2036trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63e2b5e5f5a2f8ad797d663e201adeba2f8806b7ae0018b5e5f598f8800048e8be20001239f1980035dd8be201ad73404980035dd00080001238006006b7ae
noncomputable def c2036trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31f5cd639df17d7358e77c5e35ae39c0c7af358e77c5ebcd639c0c780038af7c5e000e2bc044800038363e39ae5f5a2f8e6b97d67c520000e0c0c78d6b8e7
noncomputable def c2036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1718327254) c2036trl c2036trr
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715974092237) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcd72b5e6b9aaf351ad601ac0018000), (unpackWindows 9 3 5 0x3e33012717c58f8be2f031e00300020000), c2036t⟩
theorem c2036tll_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tll.values = true := by
  decide +kernel
theorem c2036tlr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tlr.values = true := by
  decide +kernel
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1658297021) c2036tll c2036tlr (by decide +kernel) c2036tll_closed c2036tlr_closed
theorem c2036trl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trl.values = true := by
  decide +kernel
theorem c2036trr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trr.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1718327254) c2036trl c2036trr (by decide +kernel) c2036trl_closed c2036trr_closed
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715974092237) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 4908945437
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccccf0ff803ec0fb3fec3070fc0304c3c00c3c3003f0cfd
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 11308945437
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cfd0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cccf3f3cc3fe3ff8f3e00f833efcfbffe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 12588945437
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43c133f7cfd3ff3ffc33f3cfc0ff00c1
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03330ccf330ff8ffe00f833e03fbffe
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 15148945437
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3ff803e0ffbffe33f40fc0304c3c00c3c30f0f3cfd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 17708945437
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3030f00fc
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcffe00fbc3e0ffbffe
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 18988945437
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3030f00fc
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffffe00f83fe3ff8c33
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 21548945437
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3333fc3fe33f7cfd00f8ffe
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 24108945437
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff8c3303f00c100c3c3030f0cfd
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 25388945437
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03043c133f4c3c00c3c300fc00fc
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff8c330fcc0ff
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 3628953437
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f3f03c003f030fc03fc0303c000c0f030fc0c0f03c
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d003f7fffc003040fc103ff03ffc0cff0f3fcfcff0fffc
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3cc003e00ff80ffefc3f4c3fdf03f430fd3c3f4cffd
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c33cf3cf3ff3cf0ffcc30cf0cfccf3f3fcfcc03cf
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16428953437
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f403e30cc0fc00c3c3030f00c1
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 1070265457
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00803e030403003f0c0d
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 1071865457
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf300f8ccdc0cb03ec3073fc03070fc00c00fc0ff0c0d
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 4908833457
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03ec0ccc330304c0d00c0cf003f03cd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 8748833457
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf83cd3f340cd3034f0d33343fc3fc00fc3cc003030c033033c00c1
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fc03c30f033cff333cf3f33ccf03330cf333c3cc00f
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 16428833457
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03ec0ccc330304c0d00c0cf003f03cd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 17708833457
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cfc03070c103f30fc00c0cf0f3c0cfc
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc33f0cc0ff00f8c3ecf34fcdff37033
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1069809457
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304c013c043fc03f30fccff033c00f303cccc003030c03303cc333c
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc333ccc33e00fb03eccfb30233370020334cc13034f0dc3370c2
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 1070289457
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303700200f8c0100c003c03f00c1
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 1070609457
noncomputable def c2056tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03c00cf0c33c0ccc33330000c3303000cc0003c
noncomputable def c2056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc10c30730c103307300100ff0c3fc0c00400c1
noncomputable def c2056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2056tll c2056tlr
noncomputable def c2056trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8cccd0f3373ccd0c33730cd0c037300d303340ccd
noncomputable def c2056trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30c3cf30f30f3cc3033300f8033e30cfb3033
noncomputable def c2056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2056trl c2056trr
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2056t⟩
theorem c2056tll_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tll.values = true := by
  decide +kernel
theorem c2056tlr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tlr.values = true := by
  decide +kernel
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2056tll c2056tlr (by decide +kernel) c2056tll_closed c2056tlr_closed
theorem c2056trl_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trl.values = true := by
  decide +kernel
theorem c2056trr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056trr.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2056trl c2056trr (by decide +kernel) c2056trl_closed c2056trr_closed
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 2) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 1071889457
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300fb03e30ccccdc304cc13037032
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 1070617457
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc043013007c01cc070fc0004c3c00c0c3003f3001
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33c0c80f2c3c80cdc33700dc30400d3034032
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 15148873457
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c030f0000c030303c0c0f0f0
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33403c10c03400fc3cfc03ff03ffc000c1
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2059tll c2059tlr
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc333f03cfc303f03ccc003f00cfc3033003f80cfe0ff3403cd0cf340fcd000f80333
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 1070329457
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cfcfdf0f4cfdc0080c1f3f3c0103f0030f0c3c3c33f0c3d
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 1071449457
noncomputable def c2061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c3c3c00c3c3033c00fc
noncomputable def c2061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff703200f83fdf0f4cfdf3f4ffd
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  decide +kernel
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 1071929457
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004ffcfff00fc00c3c30f0f03fc
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cf03230f4cfdf3f403e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 1070337457
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f0f700200fbc010304cfc00c00fcf3f0c3d
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 1071457457
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffdf3f43fdfff7c3d0304c3d03f003033c3cf0f004cfd
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 1071937457
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cf03233f7cfd00f8c3df0040c13ff003003f03fcfff3c3d
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 2348937457
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070fc00c303003f00c1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03e30f40fdc3f703e
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 3628953457
noncomputable def c2067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d03ff000c103f0400fc000c003f003fc003fc
noncomputable def c2067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c3fd0cff430fd0c0f400fd303f403fd
noncomputable def c2067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2067tll c2067tlr
noncomputable def c2067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00f30c3cc0ffe0fff4003e00ff83033
noncomputable def c2067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c30cf03fcc3ff30033c03cf
noncomputable def c2067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2067trl c2067trr
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2067t⟩
theorem c2067tll_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tll.values = true := by
  decide +kernel
theorem c2067tlr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tlr.values = true := by
  decide +kernel
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2067tll c2067tlr (by decide +kernel) c2067tll_closed c2067tlr_closed
theorem c2067trl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067trl.values = true := by
  decide +kernel
theorem c2067trr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067trr.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2067trl c2067trr (by decide +kernel) c2067trl_closed c2067trr_closed
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 8748953457
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43fc00c033003f00c1
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 3629441497
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040fc00c00f0c3c30fc
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0400200fb0fe
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 3629761497
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c03e3304002c0fb00103040fc00c3030c3f30c1
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 3631361497
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ecf04fc100c80fe
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 4909441497
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c00f0c3c30fc
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0700200fb0fe
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 4910241497
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c33030403003f3002
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 4911841497
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf30cc03ec0f8cf3c3073fc03070fc00c00fc0ff3032
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 15148865497
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3ff3ffc0304cfcf3f3c3c00c3c3003f03fc
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3f30cfc330cf8f3efcf8cf3
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 15148945497
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00c133f40fc00c3c30f0f0cfc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcc330ff8ffefffbc33
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 16429441497
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c3040fc00c00f0c3c30fc
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f803330cc03e3f07fc1c0080fe
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 16430241497
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f00f8c33f0cfc010304cfc00c00fcf3f3002
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 3628809537
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10030700c130304c3f0003f003f0000c30030c0fc300fc
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f03fe30ff83033000fb003e0ff073fc13003403fe
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3628849537
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f003f003fc000fc00cc03330000c030300f0c03f30
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c30d33c3400cd03f04c00d03ff000c103304cc0d
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0f3e00ff80ffe000f80c3e33334c3cd33f34033e
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30cf0f33c33cf0f3cc33f30cccc3f330c3cc3ff3
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 3628873537
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f0003f0c00d
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 3628889537
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffcccff00ffc30ff0c0fccc3f033fccc0f00ff00ffc003f0000c330300cfc000fc
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0c33c33cf03ff8003e00ff8303303ff4c0fd30ff40fc1cfff000c1300f4cffd
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 3628929537
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f400fc003040fc10cfc00ff0000c030f000fc03ff0
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30330c33c33cf000f803fe30ff40ffd33ff40ffe
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 3628953537
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff400c103f04c03d003f003fc000c003f003fc00ffc
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf0c0cc30f3000f803fe03ff833f3
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 4908825537
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc30cf00ff8003e300f8303303f04c0fc0030433f0000c003f0003f00fcd
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 4908889537
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22dc99a6771ae680f5db8000899a677004580f5db85b9b54cf6e1ae6d533db85b9a03d76e1ae6cd33db8011734cf6e16e6cd33db8000003d62400000000180000134ce24000055338900008001eab0045d533db8
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32015bae03d53b1aeb80f54ec6baf54cd3b004bd5334ec5baf54cd3b004b80f54ec5baf34cd3b1cd70007ae4012f34cd3b1cd71ea99dc00087aa67708b71ea99dc22dc001eb91aebcd334ec
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981899250140) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8b700f56a622dd54cda99cd755336a622dd34cda988b70000c9e735c0003279cd74d336a6735c7aeeed5cd7267bbb522dc7aeeed40021ebbbad00007ac4804002267bbad22dc99eeed4002000058e
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ae680077570116001dd5d6e680077575b9a7aa5d3dae6a66974f01167aa5d3dae69ea974f011699a5d3d6ec80003836bb20000e0c00200f55c6000934cd71800255335c601160000e0d6e6a66974f
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859976870) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40309249) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d6a99cd333d5299a40038000), (unpackWindows 7 3 5 0xe6b88b735cd5b9a022c0020000), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981899250140) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859976870) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40309249) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 4908905537
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff40fc1f03f000c103ff7f3f0003f033f0000c003f03cfc0c0fc
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0c0cf30330c33c33fe3cffbc03e000f8c03e00ffbf3fe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 4908929537
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1133bceee12e480f1ba801131bceee12e4c6f3bb800013bcda4000200078a40000000060000000f169000011bcda4004480f1ba8
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x225d79de6948971e379a5725c78de6940025e779a5000078b48040005e6d2012254001e351c9500078d40000000c8040021e379a5
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298370870200) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x725d1bcd37889700f14de725c03c537889746f34de000803c52d800246f34b6000800012388950000a9e72540002a780024ef34b6
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12e4de7774f011278ddd3d2e49e3774f011379ddd3c0448007547725d3bcd37804480003834aaa0000e0d2e48007547
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590372353246) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964778158501) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dcf1bcef38de603c40038000), (unpackWindows 8 3 5 0x725c44b9c95112a4b9202240020000), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298370870200) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590372353246) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964778158501) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 10028817537
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f0003f0030d
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 15148801537
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc03ff0f0fc00ff033fc3c0f000fc000c003f003fc030fc
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3fff000c103f040ffe
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 16428809537
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c3c0303c3c033f0
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffcf0ff00ffc33ff003fc003f0c0fcf03f0c3fc
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3cf340fcd0ff34f0cd3c3040fc13c03433cd
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30ff0cffc3033f00f803fe03ffb3033
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16428833537
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcc0fc0c3f0003f0f0f0000c030f0cc3c003f0
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0373fc10c034cfc1c03040fc1c3f043fc1
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8003e00ff833cd00f3703cd30f3733cd
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcc0ff0c3fc00ff300cfc0330c0cf00ff
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 16428849537
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fcf00d000f803fe003f000c1000c003f00c0f00fc1
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 16428865537
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c334f3cd03f043ffc00304f00d0cff030fc00ff00ff0000c003f0003f00ffc
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff3ffccf0f33cfcc30ff0c0cc03fe03ff8333e000f8303e0fcf8f033
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 16428889537
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffc3c3f3f03c003f003f0000c3f03003fc3f0fc
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303300ff80ffe0c3fcf3fd3fff4f03d003040fc13c3f4003e
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 16428913537
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb78de2b08969e378ac6ada78de2b0896de378ac0008001e6900021e379a40000000060000000f379000011bcde400025e379a4
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179bc805ab680078d40000000c8040001e6f2014b571bc6ed16d5c6f1bb44b5603c6ed16d580f1bb401131bc6ed089680078d4
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388818868) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b6a0000e0c00200f34be00091bcd2f80448000383225b1bc5775ab6c6f15dd6ada0002a7489680f15dd6ada03c5774002000048e
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x44de376cf5b5778ddb1c04480076cf011278ddb3d6d59e376c74b56001db1d6d580076c74b5678ddb1d2d5de376c7
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570481636227) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590155352733) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6e78de37980f38de203c40038000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388818868) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570481636227) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590155352733) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 16428929537
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f0433fc03ff03ffc003f030fc000c003f003fc003fc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 16428937537
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30ff00ff4003e00ff80fc13c0f400fc000c003f00030430fd
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 16428953537
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003e00ff83033003040fc1000c003f0003f0f03d
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 17708801537
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6adb58d62b08969e358ac6ada78d62b0896d6358ac0008001e2900021e358a40000000060000000f179000011ac5e4000256358a4
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158bc805ab680078cc0000000c8040001e2f2014b571ac6ad16d5c6b1ab44b5603c6ad16d580f1ab401131ac6ad089680078cc
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388818612) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b660000e0c896c6b15d66adb1ac5758044800038300091ac52f889680f15d6225a0002679ab6800099e000803c52f9ab680f15d6
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5d6356c75b5678d5b1c044d6356c74b5758d5b1c0449e356c70112001db1d2d580076c75b56001db1d2d59e356c7
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570213200771) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388818612) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570213200771) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 18988801537
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03f83fe30cfc3f
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 2348801557
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03e3f0403e03f83c1c304cc1c3f0030c0c00fc03073c1
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 3628961557
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100080fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 3629121557
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0400203f83c103070c1000403003f30fcc0073c1
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 3629281557
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100080fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 3629441557
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3040fc00c00f0c3c30fc
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0400200fb0fe
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 3629761557
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070fc00c303003f3001
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03e3f0400200f80fe
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 3629921557
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0400203f83c103070c1000403003f30fcc0073c1
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 3630081557
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00fcc3f00c1
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03ec008c0200f80fe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 3630721557
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c00fcc3f0c01
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e3f04032c0c80fe
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 3630881557
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c00fcc3f00c1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e00c8c32f0c80fe
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3631041557
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 3631361557
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30700103040fc00c00f0c3c30fc
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ecf04fc100c80fe
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 3631521557
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070fc00c00fcc0073c1
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 4908961557
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb00200fb0fecf070c10f070fc00c00fc0304fc1
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 4909121557
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e000b00203fb3c1c3043c1000403003f30fc0304fc1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 4909281557
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8002c0080fecf070c10f070fc00c00fc0304fc1
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 4909441557
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c00f0c3c30fc
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc0fe3f0700200fb0fe
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 4909921557
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c3303043c100c00fc3007002
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 4910081557
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c330f0700200c00fc0304c02
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 4910241557
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30cc3c100c00fc0307002
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 4910721557
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc1c0c80fe0f040c1c3070fc00c00fc30073c1
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 4910881557
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c00fcc3f30c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ec0c8c32f0c80fe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 4911041557
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb03200fb0fecf070c10f070fc00c00fc0304fc1
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 4911521557
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03ec0c803e03fb3c133043c1030403003f30fcc304fc1
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 4911681557
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f073c13f040c100c00fcc3f30c1
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcff8c33303f0fe00fb03e03f83fe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 4911841557
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1c0cb0c10f073c10ff33fc00c00fcc3f00c1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf3303cccf0ffb3fec0f80fec3f8c33
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 15148865557
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ffc03043c103f3cfc00c3c30f0f03fc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff330fccff0ff8c3300f833e03f8cf3
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 15148945557
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3fe00f80fe30cc0c10f07c3c00c3c3003f0cfd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 16428961557
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03eff0700203fb3c1c3043c1f00403003f30fc0304fc1
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 16429121557
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00fcc3f3c01
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002c0080fe
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16429281557
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c00fcc3f00c1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03eff04002c0080fe
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
