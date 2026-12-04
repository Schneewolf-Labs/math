import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3566M : Machine 4 := unpackMachine4 5310883217
noncomputable def c3566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0cb0c100c00010304032
noncomputable def c3566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333fcf23ccbf3233cbc3e
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3566t⟩
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  decide +kernel
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 5566883217
noncomputable def c3567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c80cc10f304033230cc000c1000c0c03000cc030c1
noncomputable def c3567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f30c3c30cfc030c0cc300cf8f33ec000f0cc3
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3567t⟩
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 2) c3567tl.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 2) c3567tr.values = true := by
  decide +kernel
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 2) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 5630883217
noncomputable def c3568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc3203070c100c0001c004032
noncomputable def c3568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333fcf23ccbf3233cbc3e
noncomputable def c3568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3568tl c3568tr
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3568t⟩
theorem c3568tl_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tl.values = true := by
  decide +kernel
theorem c3568tr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tr.values = true := by
  decide +kernel
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3568tl c3568tr (by decide +kernel) c3568tl_closed c3568tr_closed
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 5886899217
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c80cdc33403203070c100c0c30000400d
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3e00cf00ffcc8cf20ccb3323ccbcf2
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 5886915217
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0c100c0c3003040cd
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c03333cbcf2f0f800f
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 5886939217
noncomputable def c3571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdf0c0400c1c03070301000c0303000c04c301
noncomputable def c3571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cf0c8fc32ff0cbcc32030cb0c32330c83c32
noncomputable def c3571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c3571tll c3571tlr
noncomputable def c3571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2fccc830f2cc3cb333230ccbc3320ccc8f332
noncomputable def c3571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cc00f3c0fbf03ec00cfc00f
noncomputable def c3571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3571trl c3571trr
noncomputable def c3571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c3571tl c3571tr
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3571t⟩
theorem c3571tll_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tll.values = true := by
  decide +kernel
theorem c3571tlr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tlr.values = true := by
  decide +kernel
theorem c3571tl_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c3571tll c3571tlr (by decide +kernel) c3571tll_closed c3571tlr_closed
theorem c3571trl_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571trl.values = true := by
  decide +kernel
theorem c3571trr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571trr.values = true := by
  decide +kernel
theorem c3571tr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3571trl c3571trr (by decide +kernel) c3571trl_closed c3571trr_closed
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c3571tl c3571tr (by decide +kernel) c3571tl_closed c3571tr_closed
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 5886947217
noncomputable def c3572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0cd0ccb0c100c0c3003040cd
noncomputable def c3572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3efcc8cf2f3c8033
noncomputable def c3572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3572tl c3572tr
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3572t⟩
theorem c3572tl_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tl.values = true := by
  decide +kernel
theorem c3572tr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tr.values = true := by
  decide +kernel
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3572tl c3572tr (by decide +kernel) c3572tl_closed c3572tr_closed
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 5886979217
noncomputable def c3573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80fdc3f433203070c100c0c30f004c3d
noncomputable def c3573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff0f803333cbcf230f800f
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3573t⟩
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  decide +kernel
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 5886987217
noncomputable def c3574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c3574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00ff3c8c3ef0fb00f
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3574t⟩
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tl.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tr.values = true := by
  decide +kernel
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 5886995217
noncomputable def c3575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c3f4332cccb0c100c0c3003040fd
noncomputable def c3575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c03333cbcf2f0fb033
noncomputable def c3575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3575tl c3575tr
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3575t⟩
theorem c3575tl_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tl.values = true := by
  decide +kernel
theorem c3575tr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tr.values = true := by
  decide +kernel
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3575tl c3575tr (by decide +kernel) c3575tl_closed c3575tr_closed
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 5887019217
noncomputable def c3576tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4c3c1f0f0400fdc030403c1000c030300030703c1
noncomputable def c3576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccbcf320fccb3f3203ccb0f32c0cc8c332f0cc8cf32
noncomputable def c3576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3576tll c3576tlr
noncomputable def c3576trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf03e3c3fbf0feccfc8f3f20c3cb30f20cfcbf3f2
noncomputable def c3576trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cfc003cc00f3033f30cf
noncomputable def c3576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c3576trl c3576trr
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3576t⟩
theorem c3576tll_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tll.values = true := by
  decide +kernel
theorem c3576tlr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tlr.values = true := by
  decide +kernel
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3576tll c3576tlr (by decide +kernel) c3576tll_closed c3576tlr_closed
theorem c3576trl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trl.values = true := by
  decide +kernel
theorem c3576trr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trr.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c3576trl c3576trr (by decide +kernel) c3576trl_closed c3576trr_closed
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 5887027217
noncomputable def c3577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c8f32fccbcf20cc80fdc3f40c100c0c30c307332
noncomputable def c3577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fcfef0f8cfe00cf0cf
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3577t⟩
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tl.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tr.values = true := by
  decide +kernel
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 6206883217
noncomputable def c3578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa5b004ef8c7f4b0009de00000000c8040004d23201a5b09dc7762d860009de000000000600000726918001e80027760f4b0009de0
noncomputable def c3578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24643823d2db8ef987f4b6e3be6100000190e0adfa013be5901e804ef964ffa013be59a7e804ef967ffa013be59
noncomputable def c3578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940818001) c3578tlll c3578tllr
noncomputable def c3578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x296fa77cfd201fe9df3f48f4fa77cfd2fd3e9df3f48000277c99e01dfc9a56380038003792000f348de48003a77cfd2
noncomputable def c3578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf4b277cfe2a7e91df3f6adfa477cfdaffe91df3f6807a477cfdaa7fe9df3f4adffa77cfd2fffe9df3f48ffa477cfda
noncomputable def c3578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099418816466) c3578tlrl c3578tlrr
noncomputable def c3578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038414) c3578tll c3578tlr
noncomputable def c3578trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dff813b7f2a5be04edfc8fff813b7f2a7fe04edfca9f7a7715ee3fde00257badf780095eeffde00257b807f813b7f2
noncomputable def c3578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf4b6f93c270001be4d20ed860000c27fd2c000309f0cc00004833d3fb8edfcbf4fee3b7f23d2c000120e96c0000483
noncomputable def c3578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397913585650) c3578trll c3578trlr
noncomputable def c3578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfff812ba3f000e002e8fc07f812ba3fa5be04ae8fc07a7269b2f3fe80026cbedfa0009b2fffe80026cbe9fa2771b2f
noncomputable def c3578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d8b013b8f3fd2c04ef11e96c277cb4fa5b000259bcf4fee2ba3fb7fe04ae8fffff812ba3f000f34ae8fff4fee2ba3f
noncomputable def c3578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2886085032511) c3578trrl c3578trrr
noncomputable def c3578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32749128495) c3578trl c3578trr
noncomputable def c3578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4349501100002) c3578tl c3578tr
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x13be6e3b0277be4d3b8f2690013348c0018000), (unpackWindows 19 3 5 0x1fffedffd3ff3fff4b7ff4f9e9f01ff4b63f4b1e96ffe96fd29fa1ff401e96c300038000), c3578t⟩
theorem c3578tlll_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tlll.values = true := by
  decide +kernel
theorem c3578tllr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tllr.values = true := by
  decide +kernel
theorem c3578tll_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940818001) c3578tlll c3578tllr (by decide +kernel) c3578tlll_closed c3578tllr_closed
theorem c3578tlrl_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tlrl.values = true := by
  decide +kernel
theorem c3578tlrr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tlrr.values = true := by
  decide +kernel
theorem c3578tlr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099418816466) c3578tlrl c3578tlrr (by decide +kernel) c3578tlrl_closed c3578tlrr_closed
theorem c3578tl_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038414) c3578tll c3578tlr (by decide +kernel) c3578tll_closed c3578tlr_closed
theorem c3578trll_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trll.values = true := by
  decide +kernel
theorem c3578trlr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trlr.values = true := by
  decide +kernel
theorem c3578trl_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397913585650) c3578trll c3578trlr (by decide +kernel) c3578trll_closed c3578trlr_closed
theorem c3578trrl_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trrl.values = true := by
  decide +kernel
theorem c3578trrr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trrr.values = true := by
  decide +kernel
theorem c3578trr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2886085032511) c3578trrl c3578trrr (by decide +kernel) c3578trrl_closed c3578trrr_closed
theorem c3578tr_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32749128495) c3578trl c3578trr (by decide +kernel) c3578trl_closed c3578trr_closed
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 2) c3578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4349501100002) c3578tl c3578tr (by decide +kernel) c3578tl_closed c3578tr_closed
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 6270883217
noncomputable def c3579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cfcf2f0fb00ffccb3323ccb0c100c00c10cc8cf2
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3579t⟩
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  decide +kernel
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 7742883237
noncomputable def c3580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3f8ff2f0fbffe0cc80c10f043f000c00f00c30cf2
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3580t⟩
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  decide +kernel
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 7742883257
noncomputable def c3581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf33cbc3e03040300c30332
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3581t⟩
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  decide +kernel
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 7742883277
noncomputable def c3582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333cf3e30fbc3efcf833203c830c00c03300304cf2
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3582t⟩
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  decide +kernel
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 7806883297
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3e000c0c3030433200c000c0c30cf2
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 7934883297
noncomputable def c3584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00fbc3e030c33200c030c0304cf2
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3584t⟩
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  decide +kernel
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 7998883297
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f80c3003c33200c030c0304cf2
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 8126883297
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80c3030433200c03300c30cf2
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 8190883297
noncomputable def c3587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320cc8032fc040c130cbf0c0c0430c00c03303c30f01
noncomputable def c3587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf030f0c3033cc3ef0fbcf2fcc8cf200fbf3e
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3587t⟩
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tl.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tr.values = true := by
  decide +kernel
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 8254883297
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e030c33200c030c0304cf2
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 8318883297
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333ff3e000c3030cc8cf200c030c0307c3e
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 8574883297
noncomputable def c3590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3ef0f8f3e03cc33233c830c00c03300304c3e
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3590t⟩
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  decide +kernel
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 8638883297
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3203070c10ccb30c3c3300c00c000c0c33f0c
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f3c3ccc0f00ccc3333cbcf2f0fbc33
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 8766883297
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccffffbc3ef3f80f333c83c10cc830c00c03f00304ff2
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 8830883297
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcfefff83f33fc833233c80c100c030c0f07c3e
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 8894883297
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c83f23fc80c100c03300c30332
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3fffe33fbcfe3ff80f3
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 8958883297
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0f3f3fbffe0fcccf23fc80c100c030c0ccbc3e
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 7742883337
noncomputable def c3596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf833200c030c0304cf2
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3596t⟩
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  decide +kernel
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 7742899357
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dcc040c10034001c004f0c00c030cfc30301
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2f0fbf3e3ccbf3230cbc320cc8cf2
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 7742931357
noncomputable def c3598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00040c1003430c3c30c0c00c000cf033f0c
noncomputable def c3598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2f0fbf3e3ccbf3230cbc320cc8cf2
noncomputable def c3598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3598tl c3598tr
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3598t⟩
theorem c3598tl_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tl.values = true := by
  decide +kernel
theorem c3598tr_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tr.values = true := by
  decide +kernel
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3598tl c3598tr (by decide +kernel) c3598tl_closed c3598tr_closed
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 7742939357
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3037c0dfc3000100c030c3c300c1
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc3efcf8ccffcc8cf2f0c83323ccbcf2
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 7742955357
noncomputable def c3600tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x264e20101db2ac9cb000000032010001090c804000493271c000000006000003a12180000004c9c7007682b272c
noncomputable def c3600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9939a480038003692000f090da48076800048e00000190e08000486438200012710e08076ba1248e
noncomputable def c3600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030023221) c3600tll c3600tlr
noncomputable def c3600trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b570926f28076cab25ba3b560026f28076c9325ba6aee0002a99abbba12aa601da04c96e807682b25ba
noncomputable def c3600trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b57095657c003c2499373b56005657c00049d091f3b570956f29abb8000ad66aeee84ab580038009937
noncomputable def c3600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383733194) c3600trl c3600trr
noncomputable def c3600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030022802) c3600tl c3600tr
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1095400acab20564e84a499013293a1593932742490013090c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c3600t⟩
theorem c3600tll_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tll.values = true := by
  decide +kernel
theorem c3600tlr_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tlr.values = true := by
  decide +kernel
theorem c3600tl_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030023221) c3600tll c3600tlr (by decide +kernel) c3600tll_closed c3600tlr_closed
theorem c3600trl_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600trl.values = true := by
  decide +kernel
theorem c3600trr_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600trr.values = true := by
  decide +kernel
theorem c3600tr_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383733194) c3600trl c3600trr (by decide +kernel) c3600trl_closed c3600trr_closed
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030022802) c3600tl c3600tr (by decide +kernel) c3600tl_closed c3600tr_closed
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 7742971357
noncomputable def c3601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d0004f0cfc300c1f033f303033c3000c0c303cc030c
noncomputable def c3601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8cf2f3cbf3e3ccbc320cc803233f7cfd30cbf32
noncomputable def c3601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3601tl c3601tr
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3601t⟩
theorem c3601tl_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tl.values = true := by
  decide +kernel
theorem c3601tr_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tr.values = true := by
  decide +kernel
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3601tl c3601tr (by decide +kernel) c3601tl_closed c3601tr_closed
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 7742979357
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1de0001238000586438200016910e0807adb36549000f9b4aaf407a833654900000190e0800046c320101df6cda4d00000003201000164da47000000001800000a8d8600000013691c01de0cda4d000026d2201
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef6c6d9b6f000f1b26cfcef68019b6f00016546c7cef68009dda3bdb1b277680038009b3f01df64d9b29eddaa36ca601de04d9b28003a6d2792000e000de48003c6c37927b760003298003e6ca8d6
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32122299534) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x11b6400cdb36066ca8dac9b01364da5654736546c900131b0c0018000), (unpackWindows 4 3 5 0x1de77b40038000), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32122299534) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 7742987357
noncomputable def c3603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d30f7c3dfc3000100c030c3c300c1
noncomputable def c3603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc3efcf8ccffcc8cf2f0c83323ccbcf2
noncomputable def c3603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3603tl c3603tr
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3603t⟩
theorem c3603tl_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tl.values = true := by
  decide +kernel
theorem c3603tr_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tr.values = true := by
  decide +kernel
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3603tl c3603tr (by decide +kernel) c3603tl_closed c3603tr_closed
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 7743011357
noncomputable def c3604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10330cccf330f0c00c00f00c33f0c
noncomputable def c3604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d03043c100f7c3d
noncomputable def c3604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3604tll c3604tlr
noncomputable def c3604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3230cbc320ccbf32
noncomputable def c3604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffef0fbf3ef3f8ccf
noncomputable def c3604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3604trl c3604trr
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604tll_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tll.values = true := by
  decide +kernel
theorem c3604tlr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tlr.values = true := by
  decide +kernel
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3604tll c3604tlr (by decide +kernel) c3604tll_closed c3604tlr_closed
theorem c3604trl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604trl.values = true := by
  decide +kernel
theorem c3604trr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604trr.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3604trl c3604trr (by decide +kernel) c3604trl_closed c3604trr_closed
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 7743019357
noncomputable def c3605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f07f0c00c030c3c30001
noncomputable def c3605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff7cfdf0f40fd33f43fd
noncomputable def c3605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3605tll c3605tlr
noncomputable def c3605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fffefcfbcfe333fff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3605tl c3605tr
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3605t⟩
theorem c3605tll_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tll.values = true := by
  decide +kernel
theorem c3605tlr_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tlr.values = true := by
  decide +kernel
theorem c3605tl_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3605tll c3605tlr (by decide +kernel) c3605tll_closed c3605tlr_closed
theorem c3605tr_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tr.values = true := by
  decide +kernel
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3605tl c3605tr (by decide +kernel) c3605tl_closed c3605tr_closed
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 7743035357
noncomputable def c3606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x264e20101db2ac9cb000000032010001190c804000493271c000000006000003a32180000004c9c7007682b272c
noncomputable def c3606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9939a480038003692000f190da48076800048e00000190e08000486438200012710e08076ba3248e
noncomputable def c3606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030023349) c3606tll c3606tlr
noncomputable def c3606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b571926f28076cab25ba3b560026f28076c9325ba6aee0002a99abbba32aa601da04c96e807682b25ba
noncomputable def c3606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b57195657c003c6499373b56005657c00049d191f3b571956f29abb8000ad66aeee8cab580038009937
noncomputable def c3606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383733194) c3606trl c3606trr
noncomputable def c3606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030022802) c3606tl c3606tr
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1195400acab20564e8ca499013293a3593932746490013190c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c3606t⟩
theorem c3606tll_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tll.values = true := by
  decide +kernel
theorem c3606tlr_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tlr.values = true := by
  decide +kernel
theorem c3606tl_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030023349) c3606tll c3606tlr (by decide +kernel) c3606tll_closed c3606tlr_closed
theorem c3606trl_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606trl.values = true := by
  decide +kernel
theorem c3606trr_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606trr.values = true := by
  decide +kernel
theorem c3606tr_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383733194) c3606trl c3606trr (by decide +kernel) c3606trl_closed c3606trr_closed
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030022802) c3606tl c3606tr (by decide +kernel) c3606tl_closed c3606tr_closed
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 7806883377
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80c100c8c320c30f0c00c03300033f0c
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf00f8c3efcc8cf2f3cbc3e
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 7934883377
noncomputable def c3608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc323c33f0c00c03300c300c1
noncomputable def c3608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3e33cbcf200f833e
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3608t⟩
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  decide +kernel
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 7998883377
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccbf0c030430c00c03303c30032
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f0c3c0cff0fbf3ef3c803e30f80c3
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 8126883377
noncomputable def c3610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc323c33f0c00c03300c300c1
noncomputable def c3610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf30fbc3e33cbcf200fbf3e
noncomputable def c3610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3610tl c3610tr
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3610t⟩
theorem c3610tl_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tl.values = true := by
  decide +kernel
theorem c3610tr_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tr.values = true := by
  decide +kernel
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3610tl c3610tr (by decide +kernel) c3610tl_closed c3610tr_closed
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 8190883377
noncomputable def c3611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80c100c8c323c33f0c00c03300c30301
noncomputable def c3611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf00f8c3efcc8cf2f3cbc3e
noncomputable def c3611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3611tl c3611tr
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3611t⟩
theorem c3611tl_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tl.values = true := by
  decide +kernel
theorem c3611tr_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tr.values = true := by
  decide +kernel
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3611tl c3611tr (by decide +kernel) c3611tl_closed c3611tr_closed
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 8254883377
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc323c33f0c00c03300c300c1
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf30fbc3e33cbcf200fbf3e
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 8318883377
noncomputable def c3613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccbf0c030430c00c03303c30032
noncomputable def c3613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c303030c0cff0fbf3ef3c803e30f8003
noncomputable def c3613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3613tl c3613tr
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3613t⟩
theorem c3613tl_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tl.values = true := by
  decide +kernel
theorem c3613tr_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tr.values = true := by
  decide +kernel
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3613tl c3613tr (by decide +kernel) c3613tl_closed c3613tr_closed
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 8446883377
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80c100c8c320c30f0c00c03303033f0c
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e03cc0cf00f8c3efcc8cf2f3cbc3e
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 8574883377
noncomputable def c3615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc323c33f0c00c03300c300c1
noncomputable def c3615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e03cc0cf30fbc3e33cbcf200f8f3e
noncomputable def c3615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3615tl c3615tr
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3615t⟩
theorem c3615tl_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tl.values = true := by
  decide +kernel
theorem c3615tr_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tr.values = true := by
  decide +kernel
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3615tl c3615tr (by decide +kernel) c3615tl_closed c3615tr_closed
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 8638883377
noncomputable def c3616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f3200c8c32f0c8f0cfc3000c00c03300c300c1
noncomputable def c3616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303cf0f033fc3efcf803e33cbcf230f80f3
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3616t⟩
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tl.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tr.values = true := by
  decide +kernel
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 8766883377
noncomputable def c3617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf32f0c803230c83320304f0cfc303f000c03300c303c1
noncomputable def c3617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccff3fbc3efcf803e3fcbff230fbffe
noncomputable def c3617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3617tl c3617tr
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3617t⟩
theorem c3617tl_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617tl.values = true := by
  decide +kernel
theorem c3617tr_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617tr.values = true := by
  decide +kernel
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3617tl c3617tr (by decide +kernel) c3617tl_closed c3617tr_closed
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 8830883377
noncomputable def c3618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8cf20cc8c32f0c8f320f07f0c030430c00c03303c30032
noncomputable def c3618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccff3fbc3efcf803e3fcbff230fbffe
noncomputable def c3618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3618tl c3618tr
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3618t⟩
theorem c3618tl_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618tl.values = true := by
  decide +kernel
theorem c3618tr_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618tr.values = true := by
  decide +kernel
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3618tl c3618tr (by decide +kernel) c3618tl_closed c3618tr_closed
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 8894883377
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fcbf320cc8f3233c8c3203040323c300300cc030cfc33c32
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf3ff8cfef3fbc3e00f8c3efcfbffe
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 8958883377
noncomputable def c3620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf23ccbc320ccbf3200cbf0c030430c00c03303c30c32
noncomputable def c3620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c3f3033fccffffbf3ef3f8c3effc803ef0f80f3
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3620t⟩
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tl.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tr.values = true := by
  decide +kernel
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 7806883397
noncomputable def c3621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf8003030433200c03300c30cf2
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3621t⟩
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  decide +kernel
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 7870883397
noncomputable def c3622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80c1000430100c830c3c30c0c00c000cf033f0c
noncomputable def c3622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003cc0ff03fc3efcf8cf23ccbf32f3c8003
noncomputable def c3622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3622tl c3622tr
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3622t⟩
theorem c3622tl_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tl.values = true := by
  decide +kernel
theorem c3622tr_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tr.values = true := by
  decide +kernel
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3622tl c3622tr (by decide +kernel) c3622tl_closed c3622tr_closed
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 7934883397
noncomputable def c3623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332030403230c830c3c30c0c00c000cf033f0c
noncomputable def c3623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f303fc0ff0fbf3efcc8cf2f3c8003
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3623t⟩
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623tl.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623tr.values = true := by
  decide +kernel
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 7998883397
noncomputable def c3624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c0c3000c303003ccf2f0f80c100c030c0ccbf3e
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3624t⟩
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  decide +kernel
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 8126883397
noncomputable def c3625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0fbf3e000c33200c030c0304cf2
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3625t⟩
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  decide +kernel
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 8190883397
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3200040c100c830c3c30c0c00c000cf033f0c
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003cc0ff03fc3efcf8cf23ccbf32f3c8003
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 8254883397
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332030403230c830c3c30c0c00c000cf033f0c
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f303fc0ff0fbf3efcc8cf2f3c8003
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 8318883397
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0fbf3e000c33200c030c0304cf2
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 8574883397
noncomputable def c3629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbf0c0304c32f03030c00c000c3030f0c
noncomputable def c3629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f303fc0ff0fbf3efcc8cf2f3c8033
noncomputable def c3629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3629tl c3629tr
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3629t⟩
theorem c3629tl_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tl.values = true := by
  decide +kernel
theorem c3629tr_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tr.values = true := by
  decide +kernel
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3629tl c3629tr (by decide +kernel) c3629tl_closed c3629tr_closed
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 8638883397
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3e030433233c830c3c30c0c00c000cf033f0c
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc0ff03ff0ffccfcf330cfc333ccc00f
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 8766883397
noncomputable def c3631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf00ccccff3fbc3efcfbffe33c83c10cc830c00c00f00304ff2
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3631t⟩
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  decide +kernel
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 8830883397
noncomputable def c3632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0fbf3e00cc33200c030c0304cf2
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3632t⟩
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632t.values = true := by
  decide +kernel
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 8894883397
noncomputable def c3633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccffcfbc3e3cf803333c833203c830c00c03300304c3e
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3633t⟩
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  decide +kernel
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 8958883397
noncomputable def c3634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf00cfcfefff80f3f0f8cf23fc80c100c030c0ccbf3e
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3634t⟩
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634t.values = true := by
  decide +kernel
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 7742891437
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3070fc0307f3cccf0f3c03f0c3c00f303c33c003030c3c30f3c033c
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333ccf23ccbf32f3c83323f37fcd0f370cd3337ccdcf37332
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 7742899437
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd00340c1c3040cdfcf333c3cf3cf000c0cf00cf0001
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3cbf3233cbc3ecccbc320ccb032ff3403230c8f32
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 7742915437
noncomputable def c3637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf33cbc3efcf80c10f34cf000c03300cf0332
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3637t⟩
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  decide +kernel
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 7742931437
noncomputable def c3638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333ff3e3fcbc3ef3f833203043cd3fc00300cc0cf00cf0cf2
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3638t⟩
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  decide +kernel
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 7742939437
noncomputable def c3639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10cf0f3cfcf0ff000c0cf0f3c3ff0
noncomputable def c3639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3c37f0d0f37c0d030400d303430d
noncomputable def c3639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3639tll c3639tlr
noncomputable def c3639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c3639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffef0fbf3ef3f8ccf
noncomputable def c3639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3639trl c3639trr
noncomputable def c3639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3639tl c3639tr
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3639t⟩
theorem c3639tll_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tll.values = true := by
  decide +kernel
theorem c3639tlr_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tlr.values = true := by
  decide +kernel
theorem c3639tl_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3639tll c3639tlr (by decide +kernel) c3639tll_closed c3639tlr_closed
theorem c3639trl_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639trl.values = true := by
  decide +kernel
theorem c3639trr_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639trr.values = true := by
  decide +kernel
theorem c3639tr_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3639trl c3639trr (by decide +kernel) c3639trl_closed c3639trr_closed
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3639tl c3639tr (by decide +kernel) c3639tl_closed c3639tr_closed
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 7742947437
noncomputable def c3640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3f8ff2f0fbffe0cc80c10f34ff000c0cf00cf0cf2
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3640t⟩
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640t.values = true := by
  decide +kernel
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 7742971437
noncomputable def c3641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0f3cfcf0cfcf3c3c3c00c3c3033c033c
noncomputable def c3641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf2f0f8ccf3ff7ffd33f7cfd0ff4332
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3641t⟩
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tl.values = true := by
  decide +kernel
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tr.values = true := by
  decide +kernel
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 7742979437
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf40c1f007f01f30433c3cf0cf000c0330f3c3f3c
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3ef0f8f3e033c33233c8ffdf3f43fdfff4c3e
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 7742987437
noncomputable def c3643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043fd0cc8ff000c033033c033c
noncomputable def c3643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff8ccf0f3fcfef0fbf3e33f8ffe
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3643t⟩
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tl.values = true := by
  decide +kernel
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tr.values = true := by
  decide +kernel
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 7742995437
noncomputable def c3644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc8cf2f0f80c100c0cf00cf03fd
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3644t⟩
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  decide +kernel
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 7743011437
noncomputable def c3645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333fc3e33c8ff2f3f83fd03043c13fc003033c03f00cf0332
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3645t⟩
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  decide +kernel
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 7743019437
noncomputable def c3646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcffff8ccff0f8cf23fcbcfe0ff40c10f04ff000c0cf00cf0332
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3646t⟩
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  decide +kernel
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 7743027437
noncomputable def c3647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd0cc8cf23fc033c00c033033c00c1
noncomputable def c3647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff8ccf0f3fcfef0fbf3e33f8ffe
noncomputable def c3647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3647tl c3647tr
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3647t⟩
theorem c3647tl_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tl.values = true := by
  decide +kernel
theorem c3647tr_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tr.values = true := by
  decide +kernel
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3647tl c3647tr (by decide +kernel) c3647tl_closed c3647tr_closed
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 7806883457
noncomputable def c3648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf80c3f0f8cf200f833e3304f01030433c00c003c3004332
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3648t⟩
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  decide +kernel
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 7934883457
noncomputable def c3649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccff0f833efcf833233c80c100c033c330403e
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3649t⟩
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  decide +kernel
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 7998883457
noncomputable def c3650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c0c30cfbf3e003c33233c80c100c033c3307c3e
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3650t⟩
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  decide +kernel
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 8126883457
noncomputable def c3651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccff0f833efcf8cc10cc833c00c03300304cf2
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3651t⟩
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  decide +kernel
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 8190883457
noncomputable def c3652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323307cc100cbf3c0c0433c00c03303cf00c1
noncomputable def c3652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf80c3033fc3e0cf8cf23ccbf32f3c8f3e
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3652t⟩
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tl.values = true := by
  decide +kernel
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tr.values = true := by
  decide +kernel
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 8254883457
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e330433200c033c0304cf2
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 8318883457
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333c0030cfbf3e0c0c33233c80c100c033c3307c3e
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 8446883457
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f010304cc10cf0f3c00c033030f3c01
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80f3033c33e33c8c3ef0f8f3e
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 8574883457
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf3cfbc3e0cfbf3e33c8cc10cc833c00c03300304c3e
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 8638883457
noncomputable def c3657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c13304c0100c003c0cf0f01
noncomputable def c3657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3ff3e00fbc3e0cf80f3
noncomputable def c3657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3657tl c3657tr
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3657t⟩
theorem c3657tl_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tl.values = true := by
  decide +kernel
theorem c3657tr_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tr.values = true := by
  decide +kernel
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3657tl c3657tr (by decide +kernel) c3657tl_closed c3657tr_closed
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 8766883457
noncomputable def c3658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f04fc10cc80c100c03f00cf0cc1
noncomputable def c3658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fcfef0f833efcfbffe
noncomputable def c3658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3658tl c3658tr
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3658t⟩
theorem c3658tl_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tl.values = true := by
  decide +kernel
theorem c3658tr_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tr.values = true := by
  decide +kernel
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3658tl c3658tr (by decide +kernel) c3658tl_closed c3658tr_closed
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 8830883457
noncomputable def c3659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8fc10cc8cc100c033c03043c1
noncomputable def c3659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fcfef0f833efcfbffe
noncomputable def c3659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3659tl c3659tr
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3659t⟩
theorem c3659tl_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659tl.values = true := by
  decide +kernel
theorem c3659tr_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659tr.values = true := by
  decide +kernel
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3659tl c3659tr (by decide +kernel) c3659tl_closed c3659tr_closed
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 8894883457
noncomputable def c3660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc833233c83f20304cc100c03300cf0fc1
noncomputable def c3660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cff3f8ffe0cfbf3e33fbffe
noncomputable def c3660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3660tl c3660tr
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3660t⟩
theorem c3660tl_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tl.values = true := by
  decide +kernel
theorem c3660tr_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tr.values = true := by
  decide +kernel
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3660tl c3660tr (by decide +kernel) c3660tl_closed c3660tr_closed
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 8958883457
noncomputable def c3661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c8cc100c033c0304fc1
noncomputable def c3661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333fffe0cfbf3ef3f80f3
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3661t⟩
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tl.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tr.values = true := by
  decide +kernel
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 7742883477
noncomputable def c3662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf33cbc3e03040300cf0332
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3662t⟩
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  decide +kernel
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 7806883497
noncomputable def c3663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c830c1cc304033200cf0c33c000c0c030300f000c1
noncomputable def c3663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3cc3cf30c30cf0c30f30c300cf8c33ecc00c0cc3
noncomputable def c3663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3663tl c3663tr
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c3663t⟩
theorem c3663tl_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663tl.values = true := by
  decide +kernel
theorem c3663tr_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663tr.values = true := by
  decide +kernel
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3663tl c3663tr (by decide +kernel) c3663tl_closed c3663tr_closed
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 7934883497
noncomputable def c3664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e330c33200c033c0304cf2
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3664t⟩
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  decide +kernel
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 8126883497
noncomputable def c3665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e330c33200c033c0304cf2
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3665t⟩
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  decide +kernel
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 8254883497
noncomputable def c3666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333c33efcf80c30cc8cf200c033c0307c3e
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3666t⟩
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  decide +kernel
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 8318883497
noncomputable def c3667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3e330c30f0cc8cf200c033c0307c3e
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3667t⟩
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  decide +kernel
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 8574883497
noncomputable def c3668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e33cc33200c033c0304cf2
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3668t⟩
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  decide +kernel
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 8638883497
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333ccf3f0fbc33f3cc332fcf00c10cf003030f3c3c3cf0cf2
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 8766883497
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cbc3e33cc0c100c033c0ff0332
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 8894883497
noncomputable def c3671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf83f23fcbc3e030433200c03300cf0cf2
noncomputable def c3671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3333c3cffff8cf3f3f83fe3ff83f3
noncomputable def c3671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3671tl c3671tr
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3671t⟩
theorem c3671tl_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tl.values = true := by
  decide +kernel
theorem c3671tr_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tr.values = true := by
  decide +kernel
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3671tl c3671tr (by decide +kernel) c3671tl_closed c3671tr_closed
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 8958883497
noncomputable def c3672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3ccf3f3fbffe3fcfc3e33c8ff203040300cc033c0ccbf3e
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3672t⟩
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  decide +kernel
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 7742883537
noncomputable def c3673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3fbc3efcfbffe33c83c10cc833c00c00f00304ff2
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3673t⟩
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  decide +kernel
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 7742883557
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf833200c033c0304cf2
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 7742883577
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333cf3e30fbc3efcf833203c833c00c03300304cf2
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 7806883597
noncomputable def c3676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80c3030433200c003c0cf0cf2
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3676t⟩
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  decide +kernel
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 7934883597
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0cc8cf200c033c030403e
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 7998883597
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333ff3e030c00f0cc8cf200c033c0307c3e
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 8126883597
noncomputable def c3679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80c3030433200c03300cf0cf2
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  decide +kernel
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 8190883597
noncomputable def c3680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80c100c8c323cf3f3c00c03300cf0301
noncomputable def c3680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccff3cbc3e3ccbf3233cbf3e
noncomputable def c3680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3680tl c3680tr
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3680t⟩
theorem c3680tl_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tl.values = true := by
  decide +kernel
theorem c3680tr_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tr.values = true := by
  decide +kernel
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3680tl c3680tr (by decide +kernel) c3680tl_closed c3680tr_closed
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 8254883597
noncomputable def c3681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0fbf3e030c33200c033c0304cf2
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  decide +kernel
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 8318883597
noncomputable def c3682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333ff3e000c3030cc8cf200c033c0307c3e
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3682t⟩
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  decide +kernel
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 8446883597
noncomputable def c3683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3e33cbc3e03ccf3c0304c3c00c03300cf0332
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3683t⟩
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  decide +kernel
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 8574883597
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3ef0f8f3e03cc33233c833c00c03300304c3e
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 8638883597
noncomputable def c3685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccffcf80f3303c33233c833c00c003c0307c3e
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3685t⟩
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  decide +kernel
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 8766883597
noncomputable def c3686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3fbc3efcfbffe33c83c10cc833c00c03f00304ff2
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3686t⟩
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  decide +kernel
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 8830883597
noncomputable def c3687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcffffbf3ef3f80f33fc833233c80c100c033c0f07c3e
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3687t⟩
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  decide +kernel
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 8894883597
noncomputable def c3688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c83f23fc80c100c03300cf0332
noncomputable def c3688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fffe33fbcfe3ff80f3
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3688t⟩
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tl.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tr.values = true := by
  decide +kernel
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 8958883597
noncomputable def c3689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcfefff83f3f0f8cf23fc80c100c033c0ccbf3e
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3689t⟩
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  decide +kernel
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 9022891217
noncomputable def c3690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3f8ff2f0fbffe0cc83c10c343f000c00f00304cf2
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3690t⟩
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  decide +kernel
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 9022899217
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf33cbc3e0c340300304332
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 9406907217
noncomputable def c3692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8030d0cc340c320cc0400c1000c0033000c040cc1
noncomputable def c3692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e333c83cf23f3c8f0f2003c8c0f20c3c80cf2
noncomputable def c3692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c3692tll c3692tlr
noncomputable def c3692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfbfc3e0ccfb333e0f0fb3c3e3c0fbf03e030f8fc3e
noncomputable def c3692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0333ccccf0f33c30cf0030c00cf3033cf0cf
noncomputable def c3692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3692trl c3692trr
noncomputable def c3692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c3692tl c3692tr
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c3692t⟩
theorem c3692tll_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tll.values = true := by
  decide +kernel
theorem c3692tlr_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tlr.values = true := by
  decide +kernel
theorem c3692tl_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c3692tll c3692tlr (by decide +kernel) c3692tll_closed c3692tlr_closed
theorem c3692trl_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692trl.values = true := by
  decide +kernel
theorem c3692trr_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692trr.values = true := by
  decide +kernel
theorem c3692tr_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3692trl c3692trr (by decide +kernel) c3692trl_closed c3692trr_closed
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 2) c3692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c3692tl c3692tr (by decide +kernel) c3692tl_closed c3692tr_closed
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 10046907217
noncomputable def c3693tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3332030c8033203c34030d0cc343f0d003040f010fc040301000c003f00cc040fc1
noncomputable def c3693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303e3ffc8303e33fc8f3f203fc83ff230fc8f0f200fc8c0f20fcc800f20c3c833f2
noncomputable def c3693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3693tll c3693tlr
noncomputable def c3693trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffe3cffbf3fe0cff8f0fefc3fb33fe0c3f8fc3eff0f83c3efc0f80c3ecf0fb30fe
noncomputable def c3693trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf33f3c3fcf3cf3cc3cf0cf3c0fcf3c33cc0cf0c33c00f33fffbfffe0033c03cf
noncomputable def c3693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212990) c3693trl c3693trr
noncomputable def c3693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3693tl c3693tr
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c3693t⟩
theorem c3693tll_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693tll.values = true := by
  decide +kernel
theorem c3693tlr_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693tlr.values = true := by
  decide +kernel
theorem c3693tl_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3693tll c3693tlr (by decide +kernel) c3693tll_closed c3693tlr_closed
theorem c3693trl_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693trl.values = true := by
  decide +kernel
theorem c3693trr_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693trr.values = true := by
  decide +kernel
theorem c3693tr_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212990) c3693trl c3693trr (by decide +kernel) c3693trl_closed c3693trr_closed
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 2) c3693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3693tl c3693tr (by decide +kernel) c3693tl_closed c3693tr_closed
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 9406915217
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80c30c3433200c03300304cf2
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 10046915217
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccffffbc3ef3f80f333c830d0cc80c100c03f00f04ff2
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 9022931217
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf833200c00c10c34cf2
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 9022939217
noncomputable def c3697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830d3c37f0d0034c0d00c00010307c0d
noncomputable def c3697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc3efcf8ccffcc8cf2f0c83323ccbcf2
noncomputable def c3697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3697tl c3697tr
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3697t⟩
theorem c3697tl_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697tl.values = true := by
  decide +kernel
theorem c3697tr_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697tr.values = true := by
  decide +kernel
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3697tl c3697tr (by decide +kernel) c3697tl_closed c3697tr_closed
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 9406947217
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbf0d00c8c32030430d00c03300c04f0d
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf00f8c3efcc8cf2f3cbc3e
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 10046947217
noncomputable def c3699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf32f0c803230c83323c343c10c3430100c03f00307f0d
noncomputable def c3699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccff3fbc3efcf803e3fcbff230fbffe
noncomputable def c3699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3699tl c3699tr
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3699t⟩
theorem c3699tl_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tl.values = true := by
  decide +kernel
theorem c3699tr_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tr.values = true := by
  decide +kernel
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3699tl c3699tr (by decide +kernel) c3699tl_closed c3699tr_closed
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 9086955217
noncomputable def c3700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80030c3433200c03300304cf2
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3700t⟩
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  decide +kernel
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 9406955217
noncomputable def c3701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0fbf3e000c33200c00c10c34cf2
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3701t⟩
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  decide +kernel
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 9726955217
noncomputable def c3702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc830d03343cd33c0ff000c0c303cc00c1
noncomputable def c3702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc333333fcfe3fcbc3efcfbffe
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3702t⟩
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tl.values = true := by
  decide +kernel
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tr.values = true := by
  decide +kernel
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 10046955217
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf00ccccff3fbc3efcfbffe33c830d0cc80c100c00f00f04ff2
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 9022971237
noncomputable def c3704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3dc30433dccf4cccf333cf000c0cf0c0300c1
noncomputable def c3704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cbcf2f0fb3323ccbffdcff4ffd0ccbf32
noncomputable def c3704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3704tl c3704tr
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3704t⟩
theorem c3704tl_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tl.values = true := by
  decide +kernel
theorem c3704tr_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tr.values = true := by
  decide +kernel
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3704tl c3704tr (by decide +kernel) c3704tl_closed c3704tr_closed
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 9022971257
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf433dc30703dccf70013333cccf3c003030c0cf030300c1
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0f8ccf33c8f32fccbcf20cc8c32f0c8ffd0ff73fdfff7332
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 9022971337
noncomputable def c3706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8ccf0cc8cf2f0f80c10cf430c00c0cf033303fd
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3706t⟩
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  decide +kernel
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 9022971357
noncomputable def c3707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33233cbc3e030433d00c0cf033303fd
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3707t⟩
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  decide +kernel
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 9022971397
noncomputable def c3708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33cf03033c0c3cc3f3000c0c30f0c0cf0
noncomputable def c3708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f433d3cf7f3d00f4c3df3300010307c3d
noncomputable def c3708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3708tll c3708tlr
noncomputable def c3708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233cbc320cc8f32fff4032f3f43fd3ff4c32
noncomputable def c3708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0ff0fbf3e003c30f
noncomputable def c3708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3708trl c3708trr
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3708t⟩
theorem c3708tll_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tll.values = true := by
  decide +kernel
theorem c3708tlr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tlr.values = true := by
  decide +kernel
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3708tll c3708tlr (by decide +kernel) c3708tll_closed c3708tlr_closed
theorem c3708trl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708trl.values = true := by
  decide +kernel
theorem c3708trr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708trr.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3708trl c3708trr (by decide +kernel) c3708trl_closed c3708trr_closed
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 9022971437
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cfc030433df3c3c3c00c3c3033c0cfc
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf2f0f8ccf3ff7ffd33f7cfd0ff4332
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 9022971457
noncomputable def c3710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f0cf000c3c30fcc3cf0
noncomputable def c3710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf7cc10c07f010307c3d
noncomputable def c3710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c3710tll c3710tlr
noncomputable def c3710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32f0c83323cc80320ff4ffdfff4c32
noncomputable def c3710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf3ef3c8c3ef0fbf3e
noncomputable def c3710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3710trl c3710trr
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3710t⟩
theorem c3710tll_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tll.values = true := by
  decide +kernel
theorem c3710tlr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tlr.values = true := by
  decide +kernel
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c3710tll c3710tlr (by decide +kernel) c3710tll_closed c3710tlr_closed
theorem c3710trl_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710trl.values = true := by
  decide +kernel
theorem c3710trr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710trr.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3710trl c3710trr (by decide +kernel) c3710trl_closed c3710trr_closed
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 9022971477
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33233cbc3e030433d00c0cf033f03fd
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 9022971537
noncomputable def c3712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc0304ff000c0cf00fc0cfc
noncomputable def c3712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333cff20ff433233cbc3e
noncomputable def c3712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3712tl c3712tr
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3712t⟩
theorem c3712tl_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tl.values = true := by
  decide +kernel
theorem c3712tr_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tr.values = true := by
  decide +kernel
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3712tl c3712tr (by decide +kernel) c3712tl_closed c3712tr_closed
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 9022971557
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33233cbc3e030433d00c0cf033f03fd
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
