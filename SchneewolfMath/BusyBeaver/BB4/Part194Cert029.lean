import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c3206M : Machine 4 := unpackMachine4 18306079597
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fccfd0fcbc3c00c0c3c03c7c03
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 18370079217
noncomputable def c3207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fccfd0fc8c3d00c00f1f0f7c03
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3207t⟩
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  decide +kernel
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 18469279217
noncomputable def c3208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff30fbcfd0fc80f100c3c3033f7c3e
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3208t⟩
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  decide +kernel
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 18626079217
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd0fc80f100c3c3033f7c33
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 18946079237
noncomputable def c3210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2f3300f100c300c33330f1
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcbc33f0ffcff
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3210t⟩
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tl.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 18946079257
noncomputable def c3211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd03f43f1c0f70fdff303cc3f30ccc00c03f0f3300f1
noncomputable def c3211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcfcf30fcfc333ff43f233cfff3
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3211t⟩
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tl.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tr.values = true := by
  decide +kernel
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 18946079337
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133f4fcc3333cccff3030c3c30c0c00c000cf033f0c
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0fff330fcbc33f3cff3f
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 18946079357
noncomputable def c3213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff43f2fcf433d3cf4cfd03c4fccff30ccc00c03f0f3303f1
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3213t⟩
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tl.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 18946079397
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3333ff43f133f43f2ff303cc3f30ccc00c00f0f3300f1
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0fffc3f0cfcff333cfcf3ffccf3f
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 18946079437
noncomputable def c3215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd33f0030f0c3c3cf3f03f2
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3215t⟩
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  decide +kernel
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 18946079537
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ff43f2f0cccff
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 18946079557
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4cfd0ff7cfc00c03f033f00f1
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 18946079597
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccfd0fcbcfc00c0cfc03c7c33
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 19010079217
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f2f0cccfd00c00f1f3f7c3f
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 24386079457
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0fc83c303c4c3d00c00fc0ff0cfd
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 24386079497
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fccfd3ff43fc00c00fc03c43f2
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 25026079237
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cfdff333cc3f300f1f3330cc333300c00c000c03303cc
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcff3ffcf3ff0fccff2ffc83f23ff7ffdcfcb3f3
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 25026079457
noncomputable def c3223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd0fc8cfff3f7c3d33f4ffc00c0cfc03c4ffd
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  decide +kernel
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
