import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3405M : Machine 4 := unpackMachine4 18944679457
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370f1f0343cd33f3cfc00c0cf0f3c00f1
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3f0bfc2ff343c2cf0b033
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 18944703457
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f30cc0c20f0bc3330340f10034cfc00c00fc00c7c0d
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 18944783457
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c0cfcf3f3c3d
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc3330fccff
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 18947847477
noncomputable def c3408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2c3c4cf1f3c4cfcf3f00fc00c3030c3f00f1
noncomputable def c3408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffcef0ccc3f0f3b3ceff08c0ef038fce
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3408t⟩
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  decide +kernel
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 18951047477
noncomputable def c3409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f080f1c3c4cc233f3cfc00c00fcc3f3031
noncomputable def c3409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fff038c333f0bfc2303bc33
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3409t⟩
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  decide +kernel
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 18954247477
noncomputable def c3410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cfc00c00f0c3c3cfc
noncomputable def c3410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38fc2ff083c2ffc4002c00b3c2
noncomputable def c3410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3410tll c3410tlr
noncomputable def c3410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff38033f0cf3ce033b0ce0f38fce
noncomputable def c3410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3410trl c3410trr
noncomputable def c3410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3410tl c3410tr
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3410t⟩
theorem c3410tll_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tll.values = true := by
  decide +kernel
theorem c3410tlr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tlr.values = true := by
  decide +kernel
theorem c3410tl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3410tll c3410tlr (by decide +kernel) c3410tll_closed c3410tlr_closed
theorem c3410trl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410trl.values = true := by
  decide +kernel
theorem c3410trr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410trr.values = true := by
  decide +kernel
theorem c3410tr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3410trl c3410trr (by decide +kernel) c3410trl_closed c3410trr_closed
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3410tl c3410tr (by decide +kernel) c3410tl_closed c3410tr_closed
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 18970247477
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380020f0800ef3f00f100c00f033f03f1
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff00cfc3330fccff
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 18944647537
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 18944663557
noncomputable def c3413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc40031003c700f10c3f330fc000c000fcc03f0f0fc
noncomputable def c3413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3703cd30f3433cdc0334c0cd00037000d0033403cd
noncomputable def c3413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c3413tll c3413tlr
noncomputable def c3413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30333c0cccfc20ff0b3fc230f080fc2c030803c2c0f0b0fc2
noncomputable def c3413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fff30ff00fff03ff003ff00ff000fc303f3c0fc30ff
noncomputable def c3413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3413trl c3413trr
noncomputable def c3413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c3413tl c3413tr
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3413t⟩
theorem c3413tll_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tll.values = true := by
  decide +kernel
theorem c3413tlr_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tlr.values = true := by
  decide +kernel
theorem c3413tl_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c3413tll c3413tlr (by decide +kernel) c3413tll_closed c3413tlr_closed
theorem c3413trl_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413trl.values = true := by
  decide +kernel
theorem c3413trr_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413trr.values = true := by
  decide +kernel
theorem c3413tr_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3413trl c3413trr (by decide +kernel) c3413trl_closed c3413trr_closed
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c3413tl c3413tr (by decide +kernel) c3413tl_closed c3413tr_closed
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 18944679557
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3cd00c0cfc03c43c2
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 18944695557
noncomputable def c3415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cd0337ffc03c4ccdf3f3f3c33f033c00c03303cf0ffc
noncomputable def c3415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff330f0bc33f3ccf3f
noncomputable def c3415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3415tl c3415tr
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3415t⟩
theorem c3415tl_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tl.values = true := by
  decide +kernel
theorem c3415tr_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tr.values = true := by
  decide +kernel
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3415tl c3415tr (by decide +kernel) c3415tl_closed c3415tr_closed
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 18944703557
noncomputable def c3416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ffc00c4331f3f03fc00c00fc33f0ffc
noncomputable def c3416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083cd3f37fcd0c34f0d0034c0df037f0d
noncomputable def c3416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3416tll c3416tlr
noncomputable def c3416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c3416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3416trl c3416trr
noncomputable def c3416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3416tl c3416tr
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3416t⟩
theorem c3416tll_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tll.values = true := by
  decide +kernel
theorem c3416tlr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tlr.values = true := by
  decide +kernel
theorem c3416tl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3416tll c3416tlr (by decide +kernel) c3416tll_closed c3416tlr_closed
theorem c3416trl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416trl.values = true := by
  decide +kernel
theorem c3416trr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416trr.values = true := by
  decide +kernel
theorem c3416tr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3416trl c3416trr (by decide +kernel) c3416trl_closed c3416trr_closed
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3416tl c3416tr (by decide +kernel) c3416tl_closed c3416tr_closed
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 18944719557
noncomputable def c3417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f0bc333f343f10f37fcdfff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c3417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c3417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3417tl c3417tr
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3417t⟩
theorem c3417tl_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tl.values = true := by
  decide +kernel
theorem c3417tr_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tr.values = true := by
  decide +kernel
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3417tl c3417tr (by decide +kernel) c3417tl_closed c3417tr_closed
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 18944735557
noncomputable def c3418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3fd00c0cfc03c43c2
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  decide +kernel
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 18944759557
noncomputable def c3419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fffff43fd3ff7cfc00c0cfc03c43c2
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3419t⟩
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  decide +kernel
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 18944775557
noncomputable def c3420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc3330fccff
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3420t⟩
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tl.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tr.values = true := by
  decide +kernel
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 18944783557
noncomputable def c3421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20ff4ffdfff40f100c0cfcf3f03f1
noncomputable def c3421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3421t⟩
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tl.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tr.values = true := by
  decide +kernel
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 18944799557
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083fd3ff7ffdf3f00f100c03f033f03f1
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 18954247577
noncomputable def c3423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c3423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38fc2ff083c23fc7ff1000b3c2
noncomputable def c3423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3423tll c3423tlr
noncomputable def c3423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc033f0ccfcec3383cecf3bfce
noncomputable def c3423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3423trl c3423trr
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3423t⟩
theorem c3423tll_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tll.values = true := by
  decide +kernel
theorem c3423tlr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tlr.values = true := by
  decide +kernel
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3423tll c3423tlr (by decide +kernel) c3423tll_closed c3423tlr_closed
theorem c3423trl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423trl.values = true := by
  decide +kernel
theorem c3423trr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423trr.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3423trl c3423trr (by decide +kernel) c3423trl_closed c3423trr_closed
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 18963847577
noncomputable def c3424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00c03300cf00fc
noncomputable def c3424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f380ce03c40c20f08cce
noncomputable def c3424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3424tll c3424tlr
noncomputable def c3424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300fccf3f0ccf33fccfcf3
noncomputable def c3424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3424trl c3424trr
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3424t⟩
theorem c3424tll_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tll.values = true := by
  decide +kernel
theorem c3424tlr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tlr.values = true := by
  decide +kernel
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3424tll c3424tlr (by decide +kernel) c3424tll_closed c3424tlr_closed
theorem c3424trl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424trl.values = true := by
  decide +kernel
theorem c3424trr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424trr.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3424trl c3424trr (by decide +kernel) c3424trl_closed c3424trr_closed
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 18970247577
noncomputable def c3425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c00f00fc3cfc
noncomputable def c3425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce0c38f0efc38c0e0c083c2003bc0e
noncomputable def c3425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3425tll c3425tlr
noncomputable def c3425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff303cfcf30fcc333ff38033f0cff33
noncomputable def c3425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c3425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3425trl c3425trr
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3425t⟩
theorem c3425tll_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tll.values = true := by
  decide +kernel
theorem c3425tlr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tlr.values = true := by
  decide +kernel
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3425tll c3425tlr (by decide +kernel) c3425tll_closed c3425tlr_closed
theorem c3425trl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425trl.values = true := by
  decide +kernel
theorem c3425trr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425trr.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3425trl c3425trr (by decide +kernel) c3425trl_closed c3425trr_closed
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 18973447577
noncomputable def c3426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333ff3bc330f383f10f08fcefff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3426t⟩
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tl.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 18995847577
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ffbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 19005447577
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83c20ff8ffef3f00f100c03f033f03f1
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 18944647597
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c2f0cfcfc00c0cfc03c7c3f
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 19008655237
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0bc3330fcccd0f080f100c300cc3c73c2
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 19008655257
noncomputable def c3431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080cdc334ccd00c40f100c000cc0330f1
noncomputable def c3431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc330f0b3c23f0bc33
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3431t⟩
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tl.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tr.values = true := by
  decide +kernel
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 19008655277
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0ccfc200ccc3f0f08ccd00080f100c300cc3c73c2
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 19008655297
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc333f0803330fcccd0f080f100c300cc3c73c2
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 19008655337
noncomputable def c3434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcccd0f0bc33c0300f100c0c3000300cd
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  decide +kernel
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 19008655397
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff00ccc33f0cc0cd333700c00c000c03c43c2
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 19008655537
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ccdcff30fc0ff00f1c0f0ff0ffc3cf000c0cf00fc00fc
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fffcd0f34fcd0f0bc3f
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 19008655597
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343c20f34ccdf334fcd03c43fccff00fc00c303cc3f03f1
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffff330fc3f333cfcf33fcfc3f
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 19011871217
noncomputable def c3438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc03bc3330fc3c2cf0b0f100c00f13334fc2
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3438t⟩
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  decide +kernel
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 19027871217
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc00ec03bc330334ccd00c0c3003c43c2
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 19043871217
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff03e3f0803ef0cc3c2c334ccdc3c403030c00f103373c2
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 19059871217
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343c20f34ccdf334fcd03c4ff0ffc3cf000c0cf00fc03f1
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fc3fe03fb0fecffbc3f
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 19008695257
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcccd00c030c03c43c2
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 19008695277
noncomputable def c3443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x678009e2db6a004f3590000000328136a004f359016d013cac0d5b404f2b021a8013cd6401b404f2b021ab267cd3cb6ac99f34f000b267cd3c00000000600003013cd3c36ac99f34f350d013cac0
noncomputable def c3443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb6ac9e55ba4000006530236ac9e55ba6da827956e9002c9e55ba61ab27956e936a09e55ba750c8009e65000c9e55ba61a80009e65d59e04cf8b4da80009e65b6a000279961a827956e9
noncomputable def c3443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96503807533) c3443tll c3443tlr
noncomputable def c3443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5b404ce1c8cf58000483d43400261cb56d72adb5a01b400261c816d0133872d435cab6d6800072adb5a01b5cab6d6816d72adb4201b5cab6d0b50d72adb42d5b5cab6d0816d72adb5a
noncomputable def c3443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd59e04f175ecf580099f3b6a0002733e1ab27957b7b6ac9e55edc167813c5d7002c9e55ede1a80000ca7d432000329c00300037978672000120c067800058f36a0000329cdab27957b7
noncomputable def c3443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3645487711363) c3443trl c3443trr
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120249114) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9e2795026600240018000), (unpackWindows 17 3 5 0x6ada05b5a86806d6a19b6ad0d58dab0016b6a10d40da86acf059e033c0030000), c3443t⟩
theorem c3443tll_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tll.values = true := by
  decide +kernel
theorem c3443tlr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tlr.values = true := by
  decide +kernel
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96503807533) c3443tll c3443tlr (by decide +kernel) c3443tll_closed c3443tlr_closed
theorem c3443trl_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443trl.values = true := by
  decide +kernel
theorem c3443trr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443trr.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3645487711363) c3443trl c3443trr (by decide +kernel) c3443trl_closed c3443trr_closed
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 2) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120249114) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 19008695337
noncomputable def c3444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0f0bccd03c4ccd3f3430c3c30c0c00c000cf033f0c
noncomputable def c3444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3fccfcf330fff3f
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3444t⟩
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tl.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tr.values = true := by
  decide +kernel
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 19008695357
noncomputable def c3445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0cfc300313033c0c00c0330003030c
noncomputable def c3445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20f34fcdff34ccd3037c0d0337ccd
noncomputable def c3445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3445tll c3445tlr
noncomputable def c3445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c3445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3445trl c3445trr
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3445t⟩
theorem c3445tll_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tll.values = true := by
  decide +kernel
theorem c3445tlr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tlr.values = true := by
  decide +kernel
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3445tll c3445tlr (by decide +kernel) c3445tll_closed c3445tlr_closed
theorem c3445trl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445trl.values = true := by
  decide +kernel
theorem c3445trr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445trr.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3445trl c3445trr (by decide +kernel) c3445trl_closed c3445trr_closed
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 19008695377
noncomputable def c3446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c23c0cc33cd0ff340c02003c40cf1000c0030c03c3030cd
noncomputable def c3446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333f0fcfc00ff3cfccfff303cccf0f33f3cc303f
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3446t⟩
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tl.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tr.values = true := by
  decide +kernel
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 19008695397
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3300ccc33ff37ccd3f343c20337f0c03c430c00c03303c30ccd
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffff3fccfcf300fff3f
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 19008695437
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcd0f34fcd3337f3c03c7ccd0cf0ff0ffc0cf000c0330f3c0f3c
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3f0cff33ffcff3f
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 19008695477
noncomputable def c3449tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333cf0cf0333c00cf0ff30ffcc0c33c0fcc0f330fccc03330000c00330cccc33f30
noncomputable def c3449tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cd3033400f1033c7c0cd3fcf03f3ccfcf0cf3cfccf00f3cf3cf3ff3c
noncomputable def c3449tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c3449tlll c3449tllr
noncomputable def c3449tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd3cf37f3cd0cf34c3cdf0f3733cd3f3343ccdcf334cccdfc3340ccdf3337fccd
noncomputable def c3449tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0833c23f3083cc2cf30bfcc23c30830c2cc308ffcd0ff373fcdfff37f0c2
noncomputable def c3449tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c3449tlrl c3449tlrr
noncomputable def c3449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3449tll c3449tlr
noncomputable def c3449trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf33c3cff033cc3cff0f3cc0ccffc2fff083fc23cf0bf3c2cff08f033
noncomputable def c3449trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cfc333ffc0ff303f3c0fcc33ff00fffff3300ff3ff33cfcff3f33ffcc303f
noncomputable def c3449trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c3449trll c3449trlr
noncomputable def c3449trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff3c3fff0fff03fc00ff303ff30ff3fcfc3f3fcfcfccf3f3ccfff33ff3cffff3f
noncomputable def c3449trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffff3ffff3ff33fff3fffccffcc3fff0ffcfcfff33ff3cffff3fcf3ff
noncomputable def c3449trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52479) c3449trrl c3449trrr
noncomputable def c3449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209727) c3449trl c3449trr
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c3449t⟩
theorem c3449tlll_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlll.values = true := by
  decide +kernel
theorem c3449tllr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tllr.values = true := by
  decide +kernel
theorem c3449tll_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c3449tlll c3449tllr (by decide +kernel) c3449tlll_closed c3449tllr_closed
theorem c3449tlrl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlrl.values = true := by
  decide +kernel
theorem c3449tlrr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlrr.values = true := by
  decide +kernel
theorem c3449tlr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c3449tlrl c3449tlrr (by decide +kernel) c3449tlrl_closed c3449tlrr_closed
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3449tll c3449tlr (by decide +kernel) c3449tll_closed c3449tlr_closed
theorem c3449trll_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trll.values = true := by
  decide +kernel
theorem c3449trlr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trlr.values = true := by
  decide +kernel
theorem c3449trl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c3449trll c3449trlr (by decide +kernel) c3449trll_closed c3449trlr_closed
theorem c3449trrl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trrl.values = true := by
  decide +kernel
theorem c3449trrr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trrr.values = true := by
  decide +kernel
theorem c3449trr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52479) c3449trrl c3449trrr (by decide +kernel) c3449trrl_closed c3449trrr_closed
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209727) c3449trl c3449trr (by decide +kernel) c3449trl_closed c3449trr_closed
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 19008695497
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cff33ff343cd3f343c23337f3c03c433c00c03303cf3ccd
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3ccff330fff3f
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 19008695537
noncomputable def c3451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343f13337ffc0ff0ffc03c4cfcfcf00fc0cf003003c03f03cf3cfc
noncomputable def c3451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccffcd0f0bc33f3ccf3f
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3451t⟩
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  decide +kernel
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 19008695557
noncomputable def c3452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2f0ccfcd3337ccdff37f3c03c433c00c03303cf00cd
noncomputable def c3452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3ff3cfff3f0fc0ff
noncomputable def c3452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3452tl c3452tr
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3452t⟩
theorem c3452tl_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tl.values = true := by
  decide +kernel
theorem c3452tr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tr.values = true := by
  decide +kernel
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3452tl c3452tr (by decide +kernel) c3452tl_closed c3452tr_closed
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 19008695577
noncomputable def c3453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf08f0330ff3433cd03f340cc20c33400f1033c4033c000c00f3003cf003cd
noncomputable def c3453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff03cfc033f0ccfc3f3f3ffccf3f30ffccfcf33c3cc3cf30cfcc303f
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3453t⟩
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tl.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tr.values = true := by
  decide +kernel
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 19008695597
noncomputable def c3454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33fccffcdf334fcd0f080f10fc4f3c00c033cfcf0ccd
noncomputable def c3454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3ff3cfff3f0fc0ff
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3454t⟩
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  decide +kernel
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 19008703217
noncomputable def c3455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f100c00310cc400d
noncomputable def c3455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ff340c20f083cd0334ccdf334fcd
noncomputable def c3455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3455tll c3455tlr
noncomputable def c3455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c3455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3455trl c3455trr
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3455t⟩
theorem c3455tll_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tll.values = true := by
  decide +kernel
theorem c3455tlr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tlr.values = true := by
  decide +kernel
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3455tll c3455tlr (by decide +kernel) c3455tll_closed c3455tlr_closed
theorem c3455trl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455trl.values = true := by
  decide +kernel
theorem c3455trr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455trr.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3455trl c3455trr (by decide +kernel) c3455trl_closed c3455trr_closed
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 19027911217
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccfc3300f08030e03c383ccd0cf3400f1000c00c300c3343fcd
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc3c3f0ccfc3f3f3cfccfff33fcccf0f33f3cc303f
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 2) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 2) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 2) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 19043911217
noncomputable def c3457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc083c23f37ccd0f37fcd0fc7ff003c7cf000c0cf03fc0ccd
noncomputable def c3457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffc333cfbf3e03cfc3f
noncomputable def c3457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3457tl c3457tr
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3457t⟩
theorem c3457tl_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tl.values = true := by
  decide +kernel
theorem c3457tr_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tr.values = true := by
  decide +kernel
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3457tl c3457tr (by decide +kernel) c3457tl_closed c3457tr_closed
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 19008719217
noncomputable def c3458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc3330f0bc33fccc3cd3f34ccd00c00f1f337fcd
noncomputable def c3458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3fffccc3f0cfc0ff
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3458t⟩
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tl.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tr.values = true := by
  decide +kernel
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 19008735277
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fc0333f0bfc2f0cc3c2f3f7002c3c4030f0300f133f73c2
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 19008735337
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2f0ccc3ff0300f100c000c3030cfd
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 19008735537
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc3330fccff
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 19043951217
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 19008775237
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2f0ccc3f0f300f100c000c0330cfd
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 19008775257
noncomputable def c3464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c43f1c3f43cc3f30ff000c03f0ffc3fcc
noncomputable def c3464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330ffffdcff4ffd0f0bc3f
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3464t⟩
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  decide +kernel
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 19008775297
noncomputable def c3465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fccfd00c03cc03c43c2
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3465t⟩
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  decide +kernel
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 19008775337
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdff303cc3f300f13c33c0c0c3000c00c03303033f0c
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff330f0bc33f3ccf3f
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 19008775357
noncomputable def c3467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c3467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd0fc433d3cf4cfd
noncomputable def c3467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3467tll c3467tlr
noncomputable def c3467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf33fcfff33ccff330f08c33f0cccf3
noncomputable def c3467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3467trl c3467trr
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3467t⟩
theorem c3467tll_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tll.values = true := by
  decide +kernel
theorem c3467tlr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tlr.values = true := by
  decide +kernel
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3467tll c3467tlr (by decide +kernel) c3467tll_closed c3467tlr_closed
theorem c3467trl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467trl.values = true := by
  decide +kernel
theorem c3467trr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467trr.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3467trl c3467trr (by decide +kernel) c3467trl_closed c3467trr_closed
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 19008775397
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f0bc333ff7cfd0ff7ffd0fc7fcc03c43cc00c03f03f30cfd
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 19008775437
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccc3ff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 19008775457
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fccfd00c03fc03c43c2
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 19008775497
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff3f40f133f4ffc00c03fcfff03c2
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 19008775537
noncomputable def c3472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c03f00ff3ffc
noncomputable def c3472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3472t⟩
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tl.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tr.values = true := by
  decide +kernel
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 19008775557
noncomputable def c3473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c3473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc3330fccff
noncomputable def c3473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3473tl c3473tr
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3473t⟩
theorem c3473tl_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tl.values = true := by
  decide +kernel
theorem c3473tr_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473tr.values = true := by
  decide +kernel
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3473tl c3473tr (by decide +kernel) c3473tl_closed c3473tr_closed
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 19008775597
noncomputable def c3474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc4cfdf3f7ffc00c03fc3ff00f1
noncomputable def c3474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3474tl c3474tr
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3474t⟩
theorem c3474tl_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tl.values = true := by
  decide +kernel
theorem c3474tr_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474tr.values = true := by
  decide +kernel
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3474tl c3474tr (by decide +kernel) c3474tl_closed c3474tr_closed
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 19008783217
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20ff4ffdfff4cfd00c00f10fc7cfd
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 19027991217
noncomputable def c3476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3f003fcfff33c0ccf3f30c0fc03ce0fff403c2033c4003003cc000f10c3f40fce
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c3476t⟩
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  decide +kernel
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 19008799217
noncomputable def c3477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c2f0cccfd00c00f1f3f7c3f
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3477t⟩
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  decide +kernel
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 19075847257
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c200c40f100c000cc0330f1
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33033b0ce333bc33
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 19075847457
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fccce033b0cef0cf3c2c3c43c230c403000f303c03c4fc2
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 19079055217
noncomputable def c3480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff333bc3330fc3c2cf0b0f100c00f1c034fc2
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3480t⟩
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  decide +kernel
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 19079095217
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d0334f3000c0c300cc00f1
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfff333338fcef0cfcf3
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 19091847237
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3383c23338ff103c43f1ffc4f0ccfc030cc3c00300cc00f00fc3f0c
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffcccfceff3bc33f3ccf3f
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 19091847257
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3c200c030c03c4cce
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 19091847277
noncomputable def c3484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x327916e9a6a804f3590000000328136a804f359352d013c8d0d53404f23425aa013cd6401b404f23425a926fcd3ca6a49bf34f000926fcd3c00000000600003013cd3c36a49bf34f012d013c8d0
noncomputable def c3484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1b5c8b652812d722d94ad49e04df8b80678009e2e049e04df8b8000722d94a00000194c0a5aa27916e9a6a89e45ba69a927916e936a49e45ba65a927916e936a89e45ba4000722d91a
noncomputable def c3484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2457409257) c3484tll c3484tlr
noncomputable def c3484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd4b404de9c8cf58000483d53400269cb54c8009e6601b400269c812d0137a7296a8002799b54d722d95236a8002799812d722d952d535c8b652806d722d952d4b5c8b654a9aa0009e66
noncomputable def c3484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96a8002737e4f58009bf3049e04f171e5a927917b7a6a49e45edf527813c5c700249e45ede9aa0000ca7d532000329c0030003797a672000120c067800058f36a8000329cda927917b7
noncomputable def c3484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662667580547) c3484trl c3484trr
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654331586890) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9e01374f2200240018000), (unpackWindows 17 3 5 0x6a9ad4b4096806d6a99a6a92d50daa535296a46d480096a4f049e033c0030000), c3484t⟩
theorem c3484tll_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tll.values = true := by
  decide +kernel
theorem c3484tlr_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tlr.values = true := by
  decide +kernel
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2457409257) c3484tll c3484tlr (by decide +kernel) c3484tll_closed c3484tlr_closed
theorem c3484trl_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484trl.values = true := by
  decide +kernel
theorem c3484trr_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484trr.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662667580547) c3484trl c3484trr (by decide +kernel) c3484trl_closed c3484trr_closed
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654331586890) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 19091847297
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cc0f330fc3c200c030c03c4cce
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 19091847337
noncomputable def c3486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfceff38cce03c43c2f33830c3c30c0c00c000cf033f0c
noncomputable def c3486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3fccfcf330fff3f
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3486t⟩
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tl.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tr.values = true := by
  decide +kernel
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 19091847357
noncomputable def c3487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30800f1033c40f0c000c0033000c300c31
noncomputable def c3487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc3fce0c0cc3cce0033830ce0333833ce
noncomputable def c3487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c3487tll c3487tlr
noncomputable def c3487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfccf0f33f3cc3f333f0cc33333ccccff33
noncomputable def c3487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc3f3f003fc3c3f000fc303f030fc333f
noncomputable def c3487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c3487trl c3487trr
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c3487t⟩
theorem c3487tll_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487tll.values = true := by
  decide +kernel
theorem c3487tlr_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487tlr.values = true := by
  decide +kernel
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c3487tll c3487tlr (by decide +kernel) c3487tll_closed c3487tlr_closed
theorem c3487trl_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487trl.values = true := by
  decide +kernel
theorem c3487trr_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487trr.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c3487trl c3487trr (by decide +kernel) c3487trl_closed c3487trr_closed
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 2) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 19091847377
noncomputable def c3488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8f0cfc300f13033c0c00c0330003030c
noncomputable def c3488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3bcce0f38fcef0380ce0f0800e3038cce
noncomputable def c3488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3488tll c3488tlr
noncomputable def c3488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf33fcfff33ccff3330cfc330ccccf3
noncomputable def c3488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3488trl c3488trr
noncomputable def c3488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3488tl c3488tr
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3488t⟩
theorem c3488tll_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tll.values = true := by
  decide +kernel
theorem c3488tlr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tlr.values = true := by
  decide +kernel
theorem c3488tl_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3488tll c3488tlr (by decide +kernel) c3488tll_closed c3488tlr_closed
theorem c3488trl_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488trl.values = true := by
  decide +kernel
theorem c3488trr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488trr.values = true := by
  decide +kernel
theorem c3488tr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3488trl c3488trr (by decide +kernel) c3488trl_closed c3488trr_closed
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3488tl c3488tr (by decide +kernel) c3488tl_closed c3488tr_closed
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 19091847397
noncomputable def c3489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10308f0c00c03300c33f0c
noncomputable def c3489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccfce333bcce0f3bfce
noncomputable def c3489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3489tll c3489tlr
noncomputable def c3489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c3489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3489trl c3489trr
noncomputable def c3489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3489tl c3489tr
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3489t⟩
theorem c3489tll_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tll.values = true := by
  decide +kernel
theorem c3489tlr_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tlr.values = true := by
  decide +kernel
theorem c3489tl_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3489tll c3489tlr (by decide +kernel) c3489tll_closed c3489tlr_closed
theorem c3489trl_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489trl.values = true := by
  decide +kernel
theorem c3489trr_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489trr.values = true := by
  decide +kernel
theorem c3489tr_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3489trl c3489trr (by decide +kernel) c3489trl_closed c3489trr_closed
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3489tl c3489tr (by decide +kernel) c3489tl_closed c3489tr_closed
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 19091847457
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcef3383ce0f08ff1ffc4cce33c7f3c03c433c00c03303cf3cf1
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3f0cff33ffcff3f
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 19091847497
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cff333f3bcce0f3bfce0f0bf3c03c433c00c03303cf0cce
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3ccff330fff3f
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 19091847537
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33383f10f0bffc0ff0ffc03c4cfcfcf00fc0cf003003c03f03cf3cfc
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffcccfceff3bc33f3ccf3f
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 19091847557
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce00f0830ce0cf3800f1000c0033c03cf00cf1
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0ccfc3f3f003fcfff33c3ccfcf33cfcc303f
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 2) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 2) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 2) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 19091847577
noncomputable def c3494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10308f3c00c03300cf3f3c
noncomputable def c3494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccfce333bcce0f3bfce
noncomputable def c3494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3494tll c3494tlr
noncomputable def c3494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f30ffc3fffcccf3f3ccff300fcf3f
noncomputable def c3494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3494tl c3494tr
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3494t⟩
theorem c3494tll_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tll.values = true := by
  decide +kernel
theorem c3494tlr_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tlr.values = true := by
  decide +kernel
theorem c3494tl_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3494tll c3494tlr (by decide +kernel) c3494tll_closed c3494tlr_closed
theorem c3494tr_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tr.values = true := by
  decide +kernel
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3494tl c3494tr (by decide +kernel) c3494tl_closed c3494tr_closed
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 19091847597
noncomputable def c3495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cff33f338fceff380f10f08f3c00c033cfcf0cce
noncomputable def c3495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3ff3cfff3f0fc0ff
noncomputable def c3495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3495tl c3495tr
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3495t⟩
theorem c3495tl_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tl.values = true := by
  decide +kernel
theorem c3495tr_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tr.values = true := by
  decide +kernel
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3495tl c3495tr (by decide +kernel) c3495tl_closed c3495tr_closed
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 19095095217
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccfc330f33833ce0ff380f0d00f0800f1000c00c3000c3430ce
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc3c3f0ccfc3f3f3cfccfff33fcccf0f33f3cc303f
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 2) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 2) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 2) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 19107847257
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08cc2f3083c2c0c40f100c0c0cf0330f1
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fff3f8c3303fb0fe33fbc33
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 19107847277
noncomputable def c3498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080c2c3083c203c70f100c0c0cf033002
noncomputable def c3498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc3300fcc3ff3f803303fb0fe33f8c33
noncomputable def c3498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3498tl c3498tr
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3498t⟩
theorem c3498tl_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tl.values = true := by
  decide +kernel
theorem c3498tr_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tr.values = true := by
  decide +kernel
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3498tl c3498tr (by decide +kernel) c3498tl_closed c3498tr_closed
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 19107847337
noncomputable def c3499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0ccc3ff0300f100c000c30303c2
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  decide +kernel
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 19107847457
noncomputable def c3500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfef0ccc3f03c43c200c3c3cf0c4cfe
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3500t⟩
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  decide +kernel
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 19107847477
noncomputable def c3501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08cc2f3083c203c70f100c0c3cf0f3c02
noncomputable def c3501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc33c0fcc3ff3fb03303fb0fe33f8c33
noncomputable def c3501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3501tl c3501tr
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3501t⟩
theorem c3501tl_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tl.values = true := by
  decide +kernel
theorem c3501tr_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tr.values = true := by
  decide +kernel
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3501tl c3501tr (by decide +kernel) c3501tl_closed c3501tr_closed
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 19107847537
noncomputable def c3502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f08ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c3502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3fbc3330fccff
noncomputable def c3502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3502tl c3502tr
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3502t⟩
theorem c3502tl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tl.values = true := by
  decide +kernel
theorem c3502tr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tr.values = true := by
  decide +kernel
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3502tl c3502tr (by decide +kernel) c3502tl_closed c3502tr_closed
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 19123847237
noncomputable def c3503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0ccc3f0f300f100c000c03303c2
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3503t⟩
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  decide +kernel
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 19123847297
noncomputable def c3504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3c200c03cc03c4cfe
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3504t⟩
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  decide +kernel
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 19123847337
noncomputable def c3505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfe0f08cfeff303cc3f300f13c33c0c0c3000c00c03303033f0c
noncomputable def c3505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff33fffbc33f3ccf3f
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3505t⟩
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tl.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tr.values = true := by
  decide +kernel
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 19123847377
noncomputable def c3506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c3506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33f833e0fc43020f08f3e
noncomputable def c3506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3506tll c3506tlr
noncomputable def c3506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f3fffbc33fccfcf3
noncomputable def c3506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3506trl c3506trr
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3506t⟩
theorem c3506tll_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tll.values = true := by
  decide +kernel
theorem c3506tlr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tlr.values = true := by
  decide +kernel
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3506tll c3506tlr (by decide +kernel) c3506tll_closed c3506tlr_closed
theorem c3506trl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506trl.values = true := by
  decide +kernel
theorem c3506trr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506trr.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3506trl c3506trr (by decide +kernel) c3506trl_closed c3506trr_closed
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 19123847397
noncomputable def c3507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43f10308fcc00c03f00f33fcc
noncomputable def c3507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0ccffe33fbcfe0ffbffe
noncomputable def c3507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3507tll c3507tlr
noncomputable def c3507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c3507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3507trl c3507trr
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3507t⟩
theorem c3507tll_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tll.values = true := by
  decide +kernel
theorem c3507tlr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tlr.values = true := by
  decide +kernel
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3507tll c3507tlr (by decide +kernel) c3507tll_closed c3507tlr_closed
theorem c3507trl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507trl.values = true := by
  decide +kernel
theorem c3507trr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507trr.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3507trl c3507trr (by decide +kernel) c3507trl_closed c3507trr_closed
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 19123847477
noncomputable def c3508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3c200c03fc03c4cfe
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3508t⟩
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  decide +kernel
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 19123847497
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33f80f10f08ffc00c03fcfff3cfe
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 19123847537
noncomputable def c3510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43f10f08ffc00c03f00ff3ffc
noncomputable def c3510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3510tl c3510tr
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3510t⟩
theorem c3510tl_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tl.values = true := by
  decide +kernel
theorem c3510tr_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tr.values = true := by
  decide +kernel
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3510tl c3510tr (by decide +kernel) c3510tl_closed c3510tr_closed
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 19123847577
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ff83f10f08cfe3ff3ffc00c03f00ff00f1
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 19123847597
noncomputable def c3512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08cfef3fbffc00c03fc3ff00f1
noncomputable def c3512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3512t⟩
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  decide +kernel
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 19127095217
noncomputable def c3513t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3f003fcfff33c0ccf3f30c0fc30fe03f3403c2033c4003003cc000f100f343ffe
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c3513t⟩
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513t.values = true := by
  decide +kernel
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 24384671257
noncomputable def c3514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f080030f0c00d00c00cc03c4002
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3514t⟩
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  decide +kernel
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 24384751257
noncomputable def c3515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c33f0b003cf0c3c200f4c0203c403003330ccc3c73c2
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3515t⟩
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  decide +kernel
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 24391047277
noncomputable def c3516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c00e000c3c303080f100080cc00c000c00c43c2
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3516t⟩
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  decide +kernel
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 24384695437
noncomputable def c3517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f08fcdff343c3f3340f13334ffcf3f03fcfff03cd
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3517t⟩
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tl.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tr.values = true := by
  decide +kernel
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 24384703437
noncomputable def c3518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c3518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3518tll c3518tlr
noncomputable def c3518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0d0334ccdf03430d03c400d3034f0d
noncomputable def c3518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0f080c33f37fcd03083c3
noncomputable def c3518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3518trl c3518trr
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3518t⟩
theorem c3518tll_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tll.values = true := by
  decide +kernel
theorem c3518tlr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tlr.values = true := by
  decide +kernel
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3518tll c3518tlr (by decide +kernel) c3518tll_closed c3518tlr_closed
theorem c3518trl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518trl.values = true := by
  decide +kernel
theorem c3518trr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518trr.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3518trl c3518trr (by decide +kernel) c3518trl_closed c3518trr_closed
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
