import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2270M : Machine 4 := unpackMachine4 5933765537
noncomputable def c2270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b1867d6ec000299f59ac2ad867d6ec32b619f5bb063220019e500003eb379400000000600000566f1802ad20019e5005580cfaa4
noncomputable def c2270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ad8fadf2c4055beb7cb15e56fadf2c5995beb7cb163220000a0400000032815b18033eb118c600cfac42ad20000a040004de3281
noncomputable def c2270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702444882864) c2270tll c2270tlr
noncomputable def c2270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x633267d5778abc99f55decaf267d57796cc99f55de644a0000c08002800058e5b18fadf2c58c63eb7cb15a4a0000c08002d66f58e
noncomputable def c2270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16c600cf6572ad867d593d79580cf6576656033d95d8c6000663f5b18000226d8c6000089bcad800198fc055beb363f
noncomputable def c2270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2270trl c2270trr
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3484894854321) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfabeb3acde033c0030000), (unpackWindows 15 3 5 0xc6656cce5792af2c6458c62d8ccad855b1995af2b015655a40028000), c2270t⟩
theorem c2270tll_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tll.values = true := by
  decide +kernel
theorem c2270tlr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tlr.values = true := by
  decide +kernel
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702444882864) c2270tll c2270tlr (by decide +kernel) c2270tll_closed c2270tlr_closed
theorem c2270trl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270trl.values = true := by
  decide +kernel
theorem c2270trr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270trr.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2270trl c2270trr (by decide +kernel) c2270trl_closed c2270trr_closed
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3484894854321) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 8493765537
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3fc0cff0f3fc033f0f0fcfc3f003fc0fcf3f03c0ccf00ff0000c003f03c0f030fc
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf3c0cc33fe0fff8f0cffc00800f103fc7fffc0fff0fffcfc0c4303e
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 12333765537
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa67de6b005580cfba40000cd3ee90ab48006794000000006000005e6f1800001a7dc6000003ef3794
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a4a0000c08004bd94cc1001336533040004de328100133669f90ab480002810000000ca040003ee3281
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1272555492) c2272tll c2272tlr
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156cd3d97c055bef363f0156033d97c002e9eca2f0001365205c00299eca2f000b79b28bc0003290483027379b35480558000483027267b3548002de6f58e000a67dd638002e9f758e0273a7b35480003d94817
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x13669ecd69f733ef3651eca3ef3669f79bc067de6cd3d867b00030000), (unpackWindows 5 3 5 0xab2ad200240028000), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1272555492) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 14893765537
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff0f3fc00ff033fcfcff030fc3c3f0f03c000c00ff0fc0f3f0fc
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0fff8f0333c3fff0020c0f800f1ffff3f03103fc433fe
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 17453765537
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 18733765537
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfe03c43f1f008ffe
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 21293765537
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfe03c43f1f008ffe
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 23853765537
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfe0fc7c0230f8ffe
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 813813557
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0dfc340f1f0c7f31f3c433c3cf0c3c00c0330f0f3f3c
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcc230fbc023337ccdfc0bc3e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 813821557
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c00c003c30f033c
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df037cf10cc7f3103c400d
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c0bccdfc340cd3334c02
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccf3ef308c3ef0fbf3e
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 813829557
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337c0d03c7cf1fc37f3cf0c7c3c00c0c3c3cf3f31
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc333cfbf3efcccc3ef0fbf02f008302f30833e
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 2093765577
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c303030f3c31
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccfe30fbc3e03fbcfe
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 3373765577
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x169280003022e5c03467c679700d19f15edc00026666da80002810000000ca05bb7000099974da68f2fb1bb700068cc015668f2fb26da800689400000000600ab480068945edc001a330ab48000281
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d3c9a3c75f9b760019d1c05c9a3c75f74da0002a6dd3680d1dd60156000120cabd80067479b7603478eb2e9c797cb62af603478e805580d1da6dba60000c08002800058e000b1e5f2bb2e980066c6
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1877571797762) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347803440030000), (unpackWindows 15 3 5 0x136ecabdba79017336d72e9b76e5edd3cb8b973a6d015655a40028000), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1877571797762) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 5933765577
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f1c3c4c3100c0c3cf0f3c31
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcfe03fb0fe33fb033
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 11053765577
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303fcfe03f8cfe30ccc3ef00803ef0c403030f3c3c03c7c3e
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 12333765577
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333fbcfef0ccc3e03c7c0230c403030f3c3cf0c40fe
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 16173765577
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 17453765577
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 18733765577
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 23853765577
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 4653765597
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc3330f8c33033c03ec3c7c02f0c403030f3c3c03c703e
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 5933765597
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f1c3c4c3100c0c3cf0f3c31
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f00cfc33003c0cf
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 12333765597
noncomputable def c2292tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x339cda2b84ce7ae8ae100262d2f742c98b4bdd33b62d2f745d1006345002527a5640000000c00024018d142c90063450b2527a564
noncomputable def c2292tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x274bdd49cedd2f75273b4635d490097a575273b5e95d490000031404025251939ce7c28ae10b240005015d10001404024635d49
noncomputable def c2292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221710527364) c2292tlll c2292tllr
noncomputable def c2292tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2d7401973625935279491140006020050002c38974019736ce7bf6862739f0da189ced8b0752739cd6a189ce7af68624914000602
noncomputable def c2292tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x97768b4c2b5dda2d30ad762d33be25d6a2d30ad75a8b4c225d49ece5ad7527b396259bd27948967049e529e118da1a89762d33be
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40371527250) c2292tlrl c2292tlrr
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 640425289) c2292tll c2292tlr
noncomputable def c2292trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1d5c00111b00018d489c002f48903000c12240c001250e1700050e240c000d489039e1d2fa36a7862c28da14b000240c002548903
noncomputable def c2292trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1704942f75718d691c014d4942f00595250bc016f4942f14bd2f489c0022c12270007a5489c52de95227000d2f489c52e2c1227
noncomputable def c2292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22219543079) c2292trll c2292trlr
noncomputable def c2292trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1dcef4ad7b773c12b5ef3b768b077773352b5eddce54ad7bced6a2c1dc02768b077b5d35a897c025a8b0772c96a2c1dcb2768b077
noncomputable def c2292trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x773da29f4c9770da2cfb5dc368b3ddcda8a7d3b5daf68b3c976fda2cf773d2fdadddce2c36b725daf68b3ed76fda2cf
noncomputable def c2292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 128019265183) c2292trrl c2292trrr
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40614928991) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169760975066) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 2 6 0xc36bf6af68b48b0d2fa2bc28be8ae83687a5da26a249e35a494c12bd295235218d006000), (unpackWindows 12 2 6 0x773cedce7b5d25d7575d114b2c9009005000), c2292t⟩
theorem c2292tlll_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlll.values = true := by
  decide +kernel
theorem c2292tllr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tllr.values = true := by
  decide +kernel
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221710527364) c2292tlll c2292tllr (by decide +kernel) c2292tlll_closed c2292tllr_closed
theorem c2292tlrl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlrl.values = true := by
  decide +kernel
theorem c2292tlrr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlrr.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40371527250) c2292tlrl c2292tlrr (by decide +kernel) c2292tlrl_closed c2292tlrr_closed
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 640425289) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trll_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trll.values = true := by
  decide +kernel
theorem c2292trlr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trlr.values = true := by
  decide +kernel
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22219543079) c2292trll c2292trlr (by decide +kernel) c2292trll_closed c2292trlr_closed
theorem c2292trrl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trrl.values = true := by
  decide +kernel
theorem c2292trrr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trrr.values = true := by
  decide +kernel
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 128019265183) c2292trrl c2292trrr (by decide +kernel) c2292trrl_closed c2292trrr_closed
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40614928991) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169760975066) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 14893765597
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0cc0fff0c40f100c0c3cf0f3c02
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 17453765597
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 18733765597
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 21293765597
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1178ca04002d6358ac2ad20000a0400000032812ad20019a5000299b38ac000000006000004e2f180000158bc600002ce358ac
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c6b1abf00011ac5e5c05580cd9a70156d9c6afc0558000483000a0001638002ce2f58e000b58bd6380003671797
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283266) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1ace3533671ac5b38d62f9c5e03340030000), (unpackWindows 4 3 5 0x15655a40028000), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283266) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 23853765597
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ff0c3fcf0fffcff833fe3cff8f0330c0f800f1fc00bf03c000c0f03cfc0c403fe
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 813973237
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3ef037cf13037c0203c7c0cf0c400c00c30303030cf1
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 813973257
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1ccc7f3103c7031f0c7f0ccc30f0c00c4331
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdfc340cdc33430dcc34c0d003700df034f0d
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcc230fbf02f008f02330bc3e
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 813973277
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c7c0c00c000c3030031
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230fb0023037c0d0008c02
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 813973297
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc033c0cfc023037c0d30f80f130c7c313030030003300cf0330f1
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 813973337
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc0df037c02f033c3100c000c30300f1
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 813973357
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc333008c0df037c0203c4031f0c4c0c00c000cf03000d
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 813973377
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0c40f10037c0c00c000c3030031
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03e0008c02f008c3e
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 813973437
noncomputable def c2305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc3f0f00cfc0f3f003cc030f0000c0f030fc0c0f0f0
noncomputable def c2305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c3fcf0f33cfccf00f3cfc0f0033cfffc0303c3c0f0333c
noncomputable def c2305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2305tll c2305tlr
noncomputable def c2305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf34f0cdfc33403cd3c037f00dfc0c400f1033c430cd
noncomputable def c2305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc3f3e3c0ccf3f3fff37f00203f343fcd3ff34303e
noncomputable def c2305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2305trl c2305trr
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2305t⟩
theorem c2305tll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tll.values = true := by
  decide +kernel
theorem c2305tlr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlr.values = true := by
  decide +kernel
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2305tll c2305tlr (by decide +kernel) c2305tll_closed c2305tlr_closed
theorem c2305trl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trl.values = true := by
  decide +kernel
theorem c2305trr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trr.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2305trl c2305trr (by decide +kernel) c2305trl_closed c2305trr_closed
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 813973457
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333037c0df008c31f0c4c3c00c003cf0f00f1
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 813973477
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0ccc023037c0df00bc3103c4c3c00c003cf0f000d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 813973497
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f037c0230fbc3103c4c3c00c003cf0f0c0d
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 813973557
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d03c7c31fcc7cf13cf3c3c0cf003c00c033030f3f3c
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3fcfbc3e3cfbc33f30bc02fc08ccdfc340cdf334c3e
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 814053237
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f008c3e30f40f1c3c7c3df3330cc333300c00c000c0333c31
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 814053277
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cc03ef0f7c02c0fb0f1f0c40f1333003003330ccf330c3d
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 814053337
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1f3300cc3333c313c33c0c0c3000c00c03303033f0c
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3fcfbc3e3cfbc33f30bc02fc08f3d30f7c3dfcf4c3e
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 814053377
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002003c4f03dfc0f7f0cc000c030cc3c333f031
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cff33e00cf8333e3ccf8f033
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 814053437
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f7c0230fbc3df0c40f130f4cfd
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 814053457
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc3df0f7c02f3f3c3100c00fc33f00f1
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 814053477
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 2094069217
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f40f100c3030f0c4cf1
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccfe30fbc3e03fbcfe
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8494245237
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f30fbcf1f00bc3e03c7c0cf0c400c00c30303030cf1
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 8494245277
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c033f008c3e30cc002f0c40f1f0300300030c0c30c7002
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 8494245297
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c033f008c3ec0cc0f130c7c313030030003300cf0330f1
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 8494245337
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc0230fbc33f033c3100c000c30300f1
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 8494245377
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbc3103c7c0c00c000c3030c31
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c03300f8c3ef0f8c33
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8494245397
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0ccc3e00cc00f03c4c31f0c4c0c00c000cf033c02
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 8494245457
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff008c3ef0ccc31f0c4c3c00c003cf0f00f1
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8494245477
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc33f008c3e003fc3103c4c3c00c003cf0f0c02
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 8494245497
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c33f0cfc3103c4c3c00c003cf0f3c02
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 8494245537
noncomputable def c2327tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f03c0ccf0303c000c003f003fc0f03c
noncomputable def c2327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff033fc3cff00cfc0c3f0f0fcfc3f003fc
noncomputable def c2327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2327tll c2327tlr
noncomputable def c2327trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f80ff1fc00bf0310fff0fffcffff000f1
noncomputable def c2327trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3ff00f0fff8f0333c03cf0cf
noncomputable def c2327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2327trl c2327trr
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2327t⟩
theorem c2327tll_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tll.values = true := by
  decide +kernel
theorem c2327tlr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlr.values = true := by
  decide +kernel
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2327tll c2327tlr (by decide +kernel) c2327tll_closed c2327tlr_closed
theorem c2327trl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trl.values = true := by
  decide +kernel
theorem c2327trr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trr.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2327trl c2327trr (by decide +kernel) c2327trl_closed c2327trr_closed
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 8494245577
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4cf1f00bc3c00c003c30f3c31
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c333303fcfef0f80fe33fbc33
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 14894309217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0080f100c3c30f0c7c0d
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffc330cf8f3efcf8cf3
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 21294245237
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff0080f1c3c4c3ef3330cc333300c00c000c0333c31
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 21294245277
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcc3e00fb03e30cf0f1f0c40f1333003003330ccf333c02
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 21294245337
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812ae26ae1b64055d5d5c442ad20000a040000003281015603570900029ab8b2c0000000060000062d218000015c5a450002bab8b2c
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1575c5a32cab48006a972ae26abaadcab8baaeab75c5a0355d89716d5d57625a4a0000c08002800058e000b8b496380558000483
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736782681817) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d5c1ab8ae2d575406ae2d2755c6ab80030000), (unpackWindows 5 3 5 0x1571015655a40028000), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736782681817) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 21294245477
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef0cfc3103c4cfc00c00fcf3f3c02
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 21294245497
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230fbc33f3f3c3100c00fc33f00f1
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 21294245537
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c03f003f03fc
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fcffef008c3e33fbc33
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 21294245577
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020f08cf1f0c40f13fc43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffef0cc3fef0fbcfe3ff8333
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 23854245217
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc33f008c3e00c3c3103c40fe
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 814613257
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3370f13337c32f0c4f0cfc3030c00c3c30cc300f1
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
