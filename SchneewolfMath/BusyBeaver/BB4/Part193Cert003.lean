import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c435M : Machine 4 := unpackMachine4 456239277
noncomputable def c435tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c435tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cccc3303ccccf3333f0c0f0333c0cccc3030cc
noncomputable def c435tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c435tlll c435tllr
noncomputable def c435tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f310f0c73c31c0cc73031000c700310c0c70c31
noncomputable def c435tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0dc0034c00d030370ff1c03c70cf1c0fc4000d
noncomputable def c435tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c435tlrl c435tlrr
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c435tll c435tlr
noncomputable def c435trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3703cd30f370fcd303370ccdc0c370f0dc0334cccd
noncomputable def c435trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff2333c803f230fc800f2330c8c33233cc8c0f2
noncomputable def c435trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c435trll c435trlr
noncomputable def c435trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333338c3ce33f3800ce33038c30e33c38c0ce
noncomputable def c435trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03ccc0ccf030fc0cc3030c00f30033300c3303
noncomputable def c435trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c435trrl c435trrr
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c435t⟩
theorem c435tlll_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlll.values = true := by
  decide +kernel
theorem c435tllr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tllr.values = true := by
  decide +kernel
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c435tlll c435tllr (by decide +kernel) c435tlll_closed c435tllr_closed
theorem c435tlrl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlrl.values = true := by
  decide +kernel
theorem c435tlrr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlrr.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c435tlrl c435tlrr (by decide +kernel) c435tlrl_closed c435tlrr_closed
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trll_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trll.values = true := by
  decide +kernel
theorem c435trlr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trlr.values = true := by
  decide +kernel
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c435trll c435trlr (by decide +kernel) c435trll_closed c435trlr_closed
theorem c435trrl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trrl.values = true := by
  decide +kernel
theorem c435trrr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trrr.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c435trrl c435trrr (by decide +kernel) c435trrl_closed c435trrr_closed
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 520239277
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7003100cc703310cc33330c000c33030cc03030cc
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0c0c0e330383303333c803f2300c8c0f2033c8c00e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 776239277
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f20334cf1f3c70cd03c7ccc00c4c0c00c0c3033330f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3333f3bfcecccf00e0f38ff20fcb3f2ffcb3ce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 840239277
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33703203c70f10334cccf330c0c00c0c30f030031
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33c038333cccf3f23fcbcf2c3c8cf20fcbff2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1032239277
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c70ccc3333300310c33330cc000c33030cc0300ccc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc030ec0c383333c0fc8c3f2300c8c0f200fc8c00e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1096239277
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c70cf1c00c400f1c03c730cc0f333300c000c330300c3333ccc
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333cccccc00e30c380333303c803f203334cccd300c8c3f2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1160239277
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cd0c3730d03343f100340f100c4331c3c700d
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03b30ecfc8ff2ffc8cf2f3c80f2c0cb332c3c83f2
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333cccc033c0cfccec338ccecf38c33
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1288279277
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4cf103c70f1f3c4cccf330c3000c30303030031
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c0f0f3b3ce3f38ff2ffc83f203cb0f2cfcb00e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 2568279277
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4031c0c40f1f030ccc00c0c303033ccc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 3848279277
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 7688279277
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f7ccc00c40f1c030c0c00c0c300030ccc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 10248279277
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3333ccc00c0c303030031
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fffc800ec03b3f203cb0f20fc8ff2
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14088279277
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcff2ffcb00ec3c83f2f3f703203cb3f2
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 16648279277
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4cccf333c3000c0c303030031
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcff2ffcb00ec3c83f2c0cbc3203cb3f2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20488279277
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f7ccc00c40f103330cc00c0c303030ccc
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffff2003b00e0fcb3f2c0c80f2c3c8ff2
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 21768279277
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 72319277
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00c40f1c3c70cc3330c0c00c0c300333ccc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c0383c3cf0cff2ffc83f203cb0f2cfc800e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 136319277
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fd3333ccc00c0c303030031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc33fcbff2c3c83f2cfcb00e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 200319277
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c3f403d03f703203c7ccc00c4c0c00c0c3033330f1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3030f0c3cf0f00e033bff2cfc8ff2003b0ce
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 392319277
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cccc333003103c330f0c000c33030cc030cf0c
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c330fc8c00e0cf0c03f2303f4c032303cb03f2
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 456319277
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33333cc0c33330cc0f333330c0fc33300c000c330300cc333f0c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033d30cf703f1c00f4033d003c700f100cc43331cccc70cf1
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff230038ccf200fc8c3f2300c8c0f2c3cf4cf3d303f40cf2
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0cccc30f30f3cc333338c0c333c38c0ce033380cc3
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 712319277
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fd3333ccc00c0c303030031
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33fcbff2c3c83f2cfcb00e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 840319277
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb03203c80fdc3c703dc3f7031f330031f03003030c0c0c33300f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cfcce33cc3f3f03bff2c03b3f2f3c83f23fc8cce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1032319277
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1db8e1352000076c90d2140001d58434850000756384d4800000d5610c00749f000012140000000000c01f4870000030000000d6c90c0000070000d214
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c5e13553d49f4800036c7400008e135b1d1d22a135b8c9400006c90c5010074836d161f0748a00000501000000003140400005610c501
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001680747872) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d235b24a0e0000090c51c08000084314702007480000283927d2000007020001d784d3d2526240000d76d1d22a13558e14000000314702
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x74980035e19300748d6e384ac749f0036d14b00002135585cc000084d6c90300002134f707801d200015f2a1d26000db911801d23558e12b
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2002349738510) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 122642715965) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xd6e33558db8e15638435e135586135b0036c00d784d56384d5e134d6c95610db2430000c0000), (unpackWindows 6 3 6 0x1d27c749849f4801d20001c0000), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001680747872) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2002349738510) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 122642715965) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1096319277
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f10ff330031003c430cc000c33030cc03033cc
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fdc0ff7003d03fc43ff1cffc700fd
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfce30038c0ce30f3803f233ff4c032303c80ff2
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f3303ccc3f30cfcc0ff3
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1160319277
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff30ccc00c0c303033ccc
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3fdc0cb0fdc3c403d03f43fd
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c460tll c460tlr
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0f3ff380f30fcf3cec3383ceffc83f2cfc8ff2c038fce
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 2571399277
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c303030031
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 15371399277
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10337ccc00c0c303330c31
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0380cec33bff20fcb3f23fc800e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 75439277
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3333f033330f000c0c3003c03f0
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f1ff300f1c3c73f1
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800ec038ff200c83f2cfcbff2
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce0f3b3ce3f38303
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 139439277
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337ccc00c0c3033300f1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f00ecfc8ff2ffc8303
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 203439277
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033fcbff2c3c83f2cfcb00e
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 395439277
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49032813b94000e474003c6546b872af2a363200000003281000e000dc50003c90371400000000601ca380001800000d9206000038e546b8
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dcd8ca8acee551b2ba2000146c900c0770072a2b00008194e08077000050e3b9546c6574ee5000038200000194e08077364850e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78174493) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1195072a3632a36401ca8d8ca8d6c91240c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78174493) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 459439277
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4be3ad6b60f0fbab5ad8c4bf6756b6312f8075ad83c3f6756b60f0f8eb5ad83c3f5b3ab60f0f8003ad8c4be000eb600038003814000000006020a38000180000eeb22050f0f8075ad8
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e16756df40780eb5b7d01e001d6df40038edc6c100015b737841890075b7d3c14000ec7400000032810000eb20a040038edc86c3c3f5ad6b6312fd6b5ad8000f5b721b000056ceb1d
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3380066605784) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x315b724d80780076ff201e1675be88078000050e00016e3707800c0edc93600016414e08f05000038200000194e0807856b5b7d01e0ead6df41893ab5b7d06255ad6df40005b9b382
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc0eb6e4b00315adb92c003bab674301e001db8ac0038eb6743000f5ad9d0c07856b6ff206255adbfc80783ab6ff201e03adbfc81890eb6ff20624eadbfc800059d6403
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105495621618) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105510558589) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xadb83b72b5b3ab61d6d675803b56b5756a3ad6cea8075ad9ceb200018000), (unpackWindows 6 3 5 0xc031201e078280038000), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3380066605784) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105495621618) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105510558589) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 779439277
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb0cdf3c40cd00c80f1c3c4ccc00c0c30f330cf1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3333f3bfcecccf0ce0f3b00effc800e033b3ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 843439277
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd3333ccc00c0c30f0300f1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333fcbff2f3c83f2cfcb00e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1035439277
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19ca8f1b53cb72a00014300038003914000f848e4500003f0918000000000602aa38000180930e00006015ca800050c
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18dbf0779550003c1d3c98000f0740000003281aab83c46d524ce0f11b54e5b83c46d500006123281
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955365320) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dcb0078e463c99b7e38995cb0078e46672c01e3918079000060e3c980000e08000006538200009194e080793f0960e
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e401e36cd9ca80788abb72a01e22ac0006df8483e5b8000eb8a4ce636fae2e55401e39b95ca80788ab
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932925807330) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3939827188610) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e37b7e003c636f7e13848c0018000), (unpackWindows 14 3 5 0x396e499caab96e599cb2b96b72ace555ca80f23c99caa80038000), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955365320) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932925807330) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3939827188610) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1099439277
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x31404001d0d67d06c00074f59f41b1089558f5a03c4a25400d680f1581558f5a03c4a25563d680f158150035a03c4a2540000203000070000d01456054000020300000000003005481c00000c01028700000300422540000203108950035a03c
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x225480000070261288f58f595605480000070289580f58f595584a20d63d65581580f58f5955d4223d63d65589580358f595400183d67db4981580358f595400070d67cd418952000035874740a0000d61d00074f59f3505d4220d63d655
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568756749260317) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x75088f58f556a05603d63d55a89580f58f5569d4220d63d55a81580358f556a25600d63d55a61288358f5569d4220000d55a815800003556a25600000d55a00060359f48d80000003147020074000002838000059f3581e00060f59f48d984a20000d55a
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x61258f59f8b4a25563d63e0c075058f59f8b5605563d63e0d289500358f230074000d67cad089558f58f835605400d63c8c075058f5a27e0184963d689f807500035a27e0000167db7588000059f358760184800d689f9089500358f23
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427307326231898) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127586298496770) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x3d67c359f58f5800d63d63c358f0000c0000), (unpackWindows 17 3 6 0x184a27508a256081580001d00061289542255581501848075000740740a8952205480001c0000), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568756749260317) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427307326231898) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127586298496770) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1163439277
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd00cb03203370cdff300f1c3c43cd
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c38ff2ffc800ef3c83f203cb0f233cb3f2
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3383ce033b0ce333b3ce
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 2571479277
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3333ccc00c0c30f033031
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcbff2c0383f2c0c8cf2f3cb3f2
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 15371479277
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7ccc00c0c303333c31
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcccef33bff20fcb3f23fcb00e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 75519277
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3ffc800e0fcb3f23fcb00e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 139519277
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f00ecfc8ff2ffc83c3
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 203519277
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3300f100c0c3033330f1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3c0380ce3fcbff2003b0ce
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 395519277
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cab8e746c0000f340dc500038e746b8000ed9d1ae0000366818000000000601ca38000180828e00006000038003714
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f05000399d0000000ca040004d032813b94000e675cabce8d84c72aed9d1b020abb6746c082ae000e1320abce8d84c
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245075093184) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77366850e00008194e08077000050e55e0000143af0500003823b953a36776f054e8d9dd3b940000e080000065382
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x157851b3a2b01dc01ce8ad5780073a2b01dd46ce8aef0551b3bd255e039d14d95783674536bc1401cef4800051b3403
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023630064546) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82368925) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36741ce946cc039ce8d6cd1340c0018000), (unpackWindows 8 3 5 0x82aee55d57800eebc1477280038000), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245075093184) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023630064546) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82368925) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 459519277
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc7cf31cc3300f31c3cc4ff0cffc303f0c000c03030cfc3030cc
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cbccf2c00c80cf2c33cb00f1003f7ff31cfcc4ff31003c700fd
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c3bcf0e300380f0ec3c3b03f230fcbfcf2cf3c8fcf200fcbc3f2
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c3f0f0ffcce00f0f03c30f33b3ccec3338cccef3338fcce
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 715519277
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf00ecfc8ff2ffc83f3
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 843519277
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3300f100c0c3033330f1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccce3fcbff2c03bcce
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1035519277
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x765d91cf7575c865d91cf7575ce415c00e7bac03b95c00e7bac0cb95c00e7bac001dd91cf7575c0000700003714000076cd23714e41470000018000000000001803b9470000018000000db6691800000700e7b6b8
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x5720a000003820000000065382865ca1cf75bf15720a1cf75bf101dca00000382000001cf6d99d01dca1cf75bf101dca0000399d0000000003281000006cd232815720a0000399d765ca1cf75bf1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1532827069273948) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x82b909eeb7caa72b9000e7b536cbb2e9eeb7caae432e9eeb7caa72b909eeb7caa01dca9edb3e26000ee9eeb7caa82b900000050e000ee0000050e72b900000050e000eedb66950e3bb2e9eeb7caa
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x72b9000073dab82b9000073dab5720a00073e6e000009edb3483000ee00073dabe432e00e7b556765ca00073e6e3bb2e00e7b556e415c0000384e3b95c1cf6d84ecbb2e00e7b556865ca00073e6e
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3581504508672078) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2588300162) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xe7b1cf759edb3000731cf6ddb6696cd230000300000), (unpackWindows 19 4 5 0xe415ccb95c3b95c57219865d9765d901dd982b9072b90e432ecbb2e3bb2e000ee5720a865ca765ca01dca0000700000), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 3) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 3) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 3) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1532827069273948) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 3) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 3) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 3) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3581504508672078) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 3) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2588300162) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1099519277
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1003c700f13ff303fcccff33ffcc3cf3033ccccf3030cc000c03030cc333f3cc
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc3f200fc80032c00cb03f2003f4fff1fffc43ff133fc7cff1cffc700fd
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ce3033bc0ce0033b000e3003b00cefffcb3ff23ffcbcff2c3fc8cff20ffc8000e
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fccffcefff3b03f30ff38cfcef3f380fce30f3bc3cec3f3b3fce
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1163519277
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb0fdc3c40fd00c8fccff30ccc00c0c30f3300f1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcf0ce0f3b00effc800e033b3ce
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 78567277
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff203c70f100c0cccf3303f2
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 142575277
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c70f13030ccc00c0c300033ccc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 142583277
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 142591277
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c303030031
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc800ec03b3f203cb0f20fc8ff2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 142631277
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03030cc0ffc33ff03ffc033f0ccfc030f0000c330303c3c0f3f0
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f34cfcd0cf3733cd03f34c0cd00f3700f1000c400f10033703cd
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc800f2c3cc8cf320fcc83332cccc80332cff34c032c0cc80f32
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0fc3c000c03c3c0f0c0f0ec3c38c3f200fcb03f230038cf0e
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 142639277
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c80f1c3c40cd3333ccc00c0c303030031
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c0030c0f3033fcbff2c3c83f2cfcb00e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 142655277
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 142671277
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3333ccc00c0c303030031
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f00e3038003cfc8ff203cb0f20fcbff2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 142711277
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 142719277
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fd3333ccc00c0c303030031
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0c0030f0f3c33fcbff2c3c83f2cfcb00e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 206575277
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 206583277
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 206591277
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ec038ff20fcb3f2ffcb0cdc3c40cdf33003030c0ccc03c4032
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
