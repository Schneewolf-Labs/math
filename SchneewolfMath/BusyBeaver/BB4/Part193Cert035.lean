import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3562M : Machine 4 := unpackMachine4 7710655457
noncomputable def c3562tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78f5d658d0000eb0ca04078800058d8cd20000a04f15bbaedd83c66eeb93b00000003281000e5751b100038003894000eeb0e25000075d618000000000600f1580001803c660001230003e5d46c4
noncomputable def c3562tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e202ba93c078f72ea4f000f9775cd8f19bbb9726000e5775cd80003baeb1f00016194e08076f72eed100000194e0a334e5ddcb901e3d76e6b633495ddcb901da02bbb44f198005726
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346487213) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19774aeebbb9ebaceebbb9700ae000aeb0c0018000), (unpackWindows 4 3 5 0x3c6603c40038000), c3562t⟩
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tl.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tr.values = true := by
  decide +kernel
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346487213) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 8990655457
noncomputable def c3563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c3563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c3563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3563tll c3563tlr
noncomputable def c3563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfdf3f7c3dffc403d30f7f3d
noncomputable def c3563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fff3830f3c3fcce03c83f23338fce
noncomputable def c3563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3563trl c3563trr
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3563t⟩
theorem c3563tll_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tll.values = true := by
  decide +kernel
theorem c3563tlr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tlr.values = true := by
  decide +kernel
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3563tll c3563tlr (by decide +kernel) c3563tll_closed c3563tlr_closed
theorem c3563trl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563trl.values = true := by
  decide +kernel
theorem c3563trr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563trr.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3563trl c3563trr (by decide +kernel) c3563trl_closed c3563trr_closed
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 10270655457
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1de000e2b4000499ba9d0001966ea740000003281002b9cb13b1f14800028101de000163400ab24c4ec000f9cb3720003b24cdd8000e000de5000000001803bd60000600ef8800048c000f2cb372000acb2c4ec
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x672c95701de02b251c0004b2c957000e56498f800acb39626002b9ce5898000324cb1f3be20015898000659238200012658e08154e739cb10552c9672c4154cb39cb100000194e0800ab259626
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91424894129) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce659cb2592b259cb2596324c015800140018000), (unpackWindows 5 3 5 0x153be203bc0038000), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91424894129) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 14110655457
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcce0cfcf3ffff43f2f3f43fd3ff4cce
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 16670655457
noncomputable def c3566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4cfc00c3c30f0f3c31
noncomputable def c3566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce33cbcf20fcbcce
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3566t⟩
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  decide +kernel
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 20510655457
noncomputable def c3567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f00f000c3c30fcc3cf0
noncomputable def c3567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c3567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3567tll c3567tlr
noncomputable def c3567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3dffc4c3df0f7f3d
noncomputable def c3567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0fc8ccef33bfce
noncomputable def c3567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3567trl c3567trr
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3567t⟩
theorem c3567tll_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tll.values = true := by
  decide +kernel
theorem c3567tlr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tlr.values = true := by
  decide +kernel
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3567tll c3567tlr (by decide +kernel) c3567tll_closed c3567tlr_closed
theorem c3567trl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567trl.values = true := by
  decide +kernel
theorem c3567trr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567trr.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3567trl c3567trr (by decide +kernel) c3567trl_closed c3567trr_closed
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 21790655457
noncomputable def c3568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff3bffdf3f4ffd03f7ff1f0f7f3d33f43f2
noncomputable def c3568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3568tl c3568tr
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3568t⟩
theorem c3568tl_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tl.values = true := by
  decide +kernel
theorem c3568tr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tr.values = true := by
  decide +kernel
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3568tl c3568tr (by decide +kernel) c3568tl_closed c3568tr_closed
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 23070655457
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7c9593bb101f2c9deec4077800058d7c520000a04000000328101de000e2b4003b26ccd4000f3bb3350ef8800048c00000000600ef58000180000e000de50003deeccd4
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5eeca9f01de02b271c000326ca9f000f3bdd998003def766600013bb2a7cef88005626000e564d8f80004d9538201f37bdeec4000006538200017654e08003b277666
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33503017905) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17bde77bb2772b277bb2776326c015800140018000), (unpackWindows 4 3 5 0x3be203bc0038000), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33503017905) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 3886655457
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f0f7cfcf0c40f130f3c3c00c0c30f0c0cfc
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03cff2ffc8cfec0c83f2c3f4cfdf3f73f2
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 16686655457
noncomputable def c3571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fcbcfdf0c8cfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3571t⟩
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  decide +kernel
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 1342655457
noncomputable def c3572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0c40f1c3c70fc33f3c3c00c3c3003f3cfc
noncomputable def c3572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3fcbff2f3f43f2cfc8cfe
noncomputable def c3572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3572tl c3572tr
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3572t⟩
theorem c3572tl_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tl.values = true := by
  decide +kernel
theorem c3572tr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tr.values = true := by
  decide +kernel
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3572tl c3572tr (by decide +kernel) c3572tl_closed c3572tr_closed
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 2622655457
noncomputable def c3573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03c70f1f0f4cfcf3f0c3c00c3c30f0f3c31
noncomputable def c3573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3fcbff2f3f43f2cfc8cfe
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3573t⟩
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  decide +kernel
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 7742655457
noncomputable def c3574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf15bfafdd89a73d7d1b1331cf5f46c4cc7257d1b1000395f46c49a7257d1b10003f5f46c4000efb0e25331c8000894000e000e25000075f618000000000600f1580001803c660001230f19f5f46a4
noncomputable def c3574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x233495fdcbd4e6200172f63988005cbd01e2000e6b4078800058d01e3d7d9634078f5fb9ad0000000ca0633480002818e620000a0669cbfaf8f49a7202be3d331c80af8f4cc72febe3d00003ec3281
noncomputable def c3574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037704033516) c3574tll c3574tlr
noncomputable def c3574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x395fd7b600016194e08f1980057a68e5afebfb46336bfafed14e5afebfb4400000653828e5a02bfb4407680afed14e5a02bfb45398f5fdcbd8e6257f72f6334f5fdcbd8e63d7f72f4076bfafed1
noncomputable def c3574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e62febe99e398bfafa678e6202be99c078bfafa4f4e6202be99e334bfafa670000febec7f31cf5fd7b6cc720015f18f19f5fd7b6cc7257f5ed8003f5fd7b69a73d7f5ed807880afa4f
noncomputable def c3574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653373323190) c3574trl c3574trr
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346629524669) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x75fd2bfbd7d9fd780af000afb0c0018000), (unpackWindows 9 3 5 0x66399a7278ce398a73101e319a40038000), c3574t⟩
theorem c3574tll_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tll.values = true := by
  decide +kernel
theorem c3574tlr_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tlr.values = true := by
  decide +kernel
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037704033516) c3574tll c3574tlr (by decide +kernel) c3574tll_closed c3574tlr_closed
theorem c3574trl_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574trl.values = true := by
  decide +kernel
theorem c3574trr_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574trr.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653373323190) c3574trl c3574trr (by decide +kernel) c3574trl_closed c3574trr_closed
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346629524669) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 9022655457
noncomputable def c3575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c3575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc4ffcfcf0cfcf3f3ffc
noncomputable def c3575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3575tll c3575tlr
noncomputable def c3575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff4f3dffc7c3d0cf7f3d
noncomputable def c3575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe03c83f233f8ffe
noncomputable def c3575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3575trl c3575trr
noncomputable def c3575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3575tl c3575tr
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3575t⟩
theorem c3575tll_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tll.values = true := by
  decide +kernel
theorem c3575tlr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tlr.values = true := by
  decide +kernel
theorem c3575tl_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3575tll c3575tlr (by decide +kernel) c3575tll_closed c3575tlr_closed
theorem c3575trl_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575trl.values = true := by
  decide +kernel
theorem c3575trr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575trr.values = true := by
  decide +kernel
theorem c3575tr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3575trl c3575trr (by decide +kernel) c3575trl_closed c3575trr_closed
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3575tl c3575tr (by decide +kernel) c3575tl_closed c3575tr_closed
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 10302655457
noncomputable def c3576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed93776229880ad4ec000ed93772229cb64ddc8aa72d93772000380037948a7202b7720ef8800048c00000000600ef580001808a720001e52a9c80addc8
noncomputable def c3576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13148005cb54c5256cb2d4077800058d000126eea7407780038ad7c520000a0539780002818a62d9353b2a98b64d4ec002ad9353b00000003281
noncomputable def c3576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927155139820) c3576tll c3576tlr
noncomputable def c3576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef880056a68a6256c9a980000065382000126c8e0800049b6382055256ee395314c9bb8e54c5326cb2d4154c9b2cb54c5256ee394154c9bb8e5
noncomputable def c3576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x364d9574c5202b659c07780ad9474c52d93651c154b64d9478a720015af800395b26be8a6326c9a9aa98c9b26a6002b26c9a98000364db1f
noncomputable def c3576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927177180838) c3576trl c3576trr
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91425025205) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126c8ad9364d015a00140018000), (unpackWindows 10 3 5 0x229c80153be354c629880ef055298a40038000), c3576t⟩
theorem c3576tll_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tll.values = true := by
  decide +kernel
theorem c3576tlr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tlr.values = true := by
  decide +kernel
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927155139820) c3576tll c3576tlr (by decide +kernel) c3576tll_closed c3576tlr_closed
theorem c3576trl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trl.values = true := by
  decide +kernel
theorem c3576trr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trr.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927177180838) c3576trl c3576trr (by decide +kernel) c3576trl_closed c3576trr_closed
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91425025205) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 14142655457
noncomputable def c3577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f43f2f3fbc3df0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3577t⟩
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  decide +kernel
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 15422655457
noncomputable def c3578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0fcbcfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3578t⟩
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  decide +kernel
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 16702655457
noncomputable def c3579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0fcbcfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3579t⟩
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  decide +kernel
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 20542655457
noncomputable def c3580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff3ff7ffdf0f4cfdf3f43f2
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3580t⟩
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  decide +kernel
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 21822655457
noncomputable def c3581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c3581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffffff43f2f3f43fd3ff4cfe
noncomputable def c3581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3581tl c3581tr
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3581t⟩
theorem c3581tl_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tl.values = true := by
  decide +kernel
theorem c3581tr_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tr.values = true := by
  decide +kernel
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3581tl c3581tr (by decide +kernel) c3581tl_closed c3581tr_closed
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 23102655457
noncomputable def c3582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bb66dccc3e6e02b7332f9b80adccc3e6ed9b7332f9b800079400000000600ef580001803be200012300038003794
noncomputable def c3582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ccdb3bb5cdf20016ed407c95b3bb5cdf256ceed4077800058d7c520000a0737780002810000000ca0407780038ad
noncomputable def c3582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996596948) c3582tll c3582tlr
noncomputable def c3582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9b95b36e6000e56cdaf800395b36e63e6e56cdb98f9b80056be00000194e080004db53823be20015a9af9b80056be
noncomputable def c3582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcdf2d9b677f37c80ad9df01f2d9b677c07780ad9c73e6f36cdb9af9bcdb36e60000d9b6a7c07c80ad9df
noncomputable def c3582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020999398) c3582trl c3582trr
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538195004341) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136ccad9b66d015a00140018000), (unpackWindows 8 3 5 0xcdf203e6f9b9f373be203bc0038000), c3582t⟩
theorem c3582tll_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tll.values = true := by
  decide +kernel
theorem c3582tlr_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tlr.values = true := by
  decide +kernel
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996596948) c3582tll c3582tlr (by decide +kernel) c3582tll_closed c3582tlr_closed
theorem c3582trl_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582trl.values = true := by
  decide +kernel
theorem c3582trr_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582trr.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020999398) c3582trl c3582trr (by decide +kernel) c3582trl_closed c3582trr_closed
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538195004341) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 3854663457
noncomputable def c3583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7cfc00c0c3033f3c31
noncomputable def c3583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f2c3f40320fc8ff2
noncomputable def c3583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3583tl c3583tr
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3583t⟩
theorem c3583tl_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tl.values = true := by
  decide +kernel
theorem c3583tr_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tr.values = true := by
  decide +kernel
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3583tl c3583tr (by decide +kernel) c3583tl_closed c3583tr_closed
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 16654663457
noncomputable def c3584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f7cfc00c3c3033f3c31
noncomputable def c3584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff230c83f2cfcbff2
noncomputable def c3584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3584tl c3584tr
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3584t⟩
theorem c3584tl_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tl.values = true := by
  decide +kernel
theorem c3584tr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tr.values = true := by
  decide +kernel
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3584tl c3584tr (by decide +kernel) c3584tl_closed c3584tr_closed
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 2590663457
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3338ff2ffcbccef0f40f1c3c7cfc00c0cfcf0c43f2
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 3870663457
noncomputable def c3586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0f1f0f40f2f3f3c3100c0c3c33f00f1
noncomputable def c3586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cccecfc8ff2ffcbcce
noncomputable def c3586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3586tl c3586tr
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3586t⟩
theorem c3586tl_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tl.values = true := by
  decide +kernel
theorem c3586tr_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tr.values = true := by
  decide +kernel
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3586tl c3586tr (by decide +kernel) c3586tl_closed c3586tr_closed
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 14110663457
noncomputable def c3587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4cfc00c0cf0f3c3c31
noncomputable def c3587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffd0fcbcce
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3587t⟩
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tl.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tr.values = true := by
  decide +kernel
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 16670663457
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3383f2333833f33c80f1f0f4cfc00c3c3cf0c7cf2
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 20510663457
noncomputable def c3589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff130f7cf1fcc40f10fc7cfc3ff00fc00c00f033f3c31
noncomputable def c3589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3f3bfce0cfc3f2333bcfd3cf7f3dfff7cce
noncomputable def c3589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3589tl c3589tr
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589tl_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589tl.values = true := by
  decide +kernel
theorem c3589tr_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589tr.values = true := by
  decide +kernel
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3589tl c3589tr (by decide +kernel) c3589tl_closed c3589tr_closed
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 21790663457
noncomputable def c3590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3dffc4c3df0f7f3103c4ffc00c0cfcf0c7cf1
noncomputable def c3590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcfceff3833f0fc8cce33f7cfdfff7cce
noncomputable def c3590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3590tl c3590tr
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3590t⟩
theorem c3590tl_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tl.values = true := by
  decide +kernel
theorem c3590tr_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tr.values = true := by
  decide +kernel
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3590tl c3590tr (by decide +kernel) c3590tl_closed c3590tr_closed
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 3886663457
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7cfc00c0c3033f3c31
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8cfef3fb3f2c3f70320fc8ff2
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 16686663457
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc3f2f3f7c3233f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 1342663457
noncomputable def c3593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1c3c4c3d33f3cfc00c00fcc3f3c31
noncomputable def c3593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfecfc8ff2ffcbcfe
noncomputable def c3593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3593tl c3593tr
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3593t⟩
theorem c3593tl_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593tl.values = true := by
  decide +kernel
theorem c3593tr_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593tr.values = true := by
  decide +kernel
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3593tl c3593tr (by decide +kernel) c3593tl_closed c3593tr_closed
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 2622663457
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf0c40f100c0cfcf3f30f1
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfecfc8ff2ffcbcfe
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 14142663457
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffc0f1f0f7cfc00c0cfcf0c43f2
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 15422663457
noncomputable def c3596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0fffc3d33f7c3100c0cfc03c7cfd
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3596t⟩
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  decide +kernel
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 16702663457
noncomputable def c3597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff03c7c3d00c0cfcf0c43f2
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3597t⟩
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  decide +kernel
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 20542663457
noncomputable def c3598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f10ff0ffc00c03f033f3ffc
noncomputable def c3598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc3f2f3f4ffdfff4cfe
noncomputable def c3598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3598tl c3598tr
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3598t⟩
theorem c3598tl_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tl.values = true := by
  decide +kernel
theorem c3598tr_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598tr.values = true := by
  decide +kernel
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3598tl c3598tr (by decide +kernel) c3598tl_closed c3598tr_closed
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 21822663457
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 78671457
noncomputable def c3600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fff2f03b3f2f0c83f23fc8cfdc3c7c3df3f0030f0c0cfc03c7cfd
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3600t⟩
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  decide +kernel
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 206671457
noncomputable def c3601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fff2303bc0e0fcb3f2f3f4032f0c8ff2
noncomputable def c3601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3601tl c3601tr
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3601t⟩
theorem c3601tl_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tl.values = true := by
  decide +kernel
theorem c3601tr_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tr.values = true := by
  decide +kernel
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3601tl c3601tr (by decide +kernel) c3601tl_closed c3601tr_closed
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 270671457
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f7cfc00c3c3033f00f1
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000cff2f0c83f2cfcbff2
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 398671457
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0030fcbcfdf0c8c0e03f40f1f0f7c3000c0c3033f0cfd
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 526671457
noncomputable def c3604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b00330cbc320fcbc3d33f4cfc00c3c3003c7cfd
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  decide +kernel
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 718671457
noncomputable def c3605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8c0ef03b3f2f3f7c320fc8ff2
noncomputable def c3605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3605tl c3605tr
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3605t⟩
theorem c3605tl_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tl.values = true := by
  decide +kernel
theorem c3605tr_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tr.values = true := by
  decide +kernel
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3605tl c3605tr (by decide +kernel) c3605tl_closed c3605tr_closed
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 846671457
noncomputable def c3606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f7cfc00c3c3033f00f1
noncomputable def c3606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfff2f03b3f230cbc320fc8ff2
noncomputable def c3606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3606tl c3606tr
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3606t⟩
theorem c3606tl_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tl.values = true := by
  decide +kernel
theorem c3606tr_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tr.values = true := by
  decide +kernel
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3606tl c3606tr (by decide +kernel) c3606tl_closed c3606tr_closed
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 910671457
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7cfc00c3c3033f00f1
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfff20fcb3f23fcbc0e
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 2590671457
noncomputable def c3608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cbc3d03c70f133f7cfcc0c7c3c00c3c3033f3c31
noncomputable def c3608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc0e3338ff2f3c83f2ffcbcce
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3608t⟩
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  decide +kernel
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 3870671457
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f7cfc03c7c3000c0c3033f30f1
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff03800fc03cff2ffc83f2c0cbc32cfc8c0e
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 8990671457
noncomputable def c3610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0ff0cbcfd30c83f2f0f403d30f4cfc00c3c3003c4cfd
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3610t⟩
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  decide +kernel
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 14110671457
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c83f2f03bc3d33f4cfc00c3c3003c7cfd
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 16670671457
noncomputable def c3612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c83f2f03bc3d33f4cfc00c3c3003c7cfd
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3612t⟩
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  decide +kernel
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 20510671457
noncomputable def c3613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff038c3ff0c8cfdf3f43f230f7cfc03c40fc00c3c3033f3c3d
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3613t⟩
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  decide +kernel
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 21790671457
noncomputable def c3614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f303bc320fcbc0e33f7c3d03f4cfc00c3c3003c7cfd
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3614t⟩
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  decide +kernel
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 238671457
noncomputable def c3615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff230fbc3e0fcb3f2f3f7032f0c8ff2
noncomputable def c3615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3615tl c3615tr
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3615t⟩
theorem c3615tl_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tl.values = true := by
  decide +kernel
theorem c3615tr_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615tr.values = true := by
  decide +kernel
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3615tl c3615tr (by decide +kernel) c3615tl_closed c3615tr_closed
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 302671457
noncomputable def c3616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7cfc00c3c3033f00f1
noncomputable def c3616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fff20fcb3f23fcbc3e
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3616t⟩
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tl.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tr.values = true := by
  decide +kernel
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 494671457
noncomputable def c3617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3617t⟩
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  decide +kernel
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 558671457
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0c83f230fbc3d33f4cfc00c3c3003c7cfd
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 750671457
noncomputable def c3619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3619t⟩
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  decide +kernel
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 878671457
noncomputable def c3620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3620t⟩
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  decide +kernel
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 942671457
noncomputable def c3621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3621t⟩
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  decide +kernel
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 1070671457
noncomputable def c3622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f7c320fc80f1f0f4cfc00c3c30f3f0cfd
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3622t⟩
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  decide +kernel
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 1134671457
noncomputable def c3623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3623t⟩
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623t.values = true := by
  decide +kernel
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 2622671457
noncomputable def c3624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c703df0f7cfc00c3c3033f00f1
noncomputable def c3624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcbc3e333f3f230cbc320fc8ff2
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3624t⟩
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tl.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tr.values = true := by
  decide +kernel
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 9022671457
noncomputable def c3625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c3625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7ff1f0f433dfcc40f1fff3c310cc7cf1
noncomputable def c3625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3625tll c3625tlr
noncomputable def c3625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3c83f2f0cbf32f3f4ffdfff40f2
noncomputable def c3625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c3625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3625trl c3625trr
noncomputable def c3625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3625tl c3625tr
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3625t⟩
theorem c3625tll_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tll.values = true := by
  decide +kernel
theorem c3625tlr_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tlr.values = true := by
  decide +kernel
theorem c3625tl_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3625tll c3625tlr (by decide +kernel) c3625tll_closed c3625tlr_closed
theorem c3625trl_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625trl.values = true := by
  decide +kernel
theorem c3625trr_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625trr.values = true := by
  decide +kernel
theorem c3625tr_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3625trl c3625trr (by decide +kernel) c3625trl_closed c3625trr_closed
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3625tl c3625tr (by decide +kernel) c3625tl_closed c3625tr_closed
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 14142671457
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 15422671457
noncomputable def c3627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c83f2f0fbc3d33f4cfc00c3c3003c7cfd
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3627t⟩
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  decide +kernel
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 16702671457
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c83f2f0fbc3d33f4cfc00c3c3003c7cfd
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 20542671457
noncomputable def c3629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cfff0c8cfdf3f43f203c4ffcfff0cfc00c3c300ff3c3d
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3629t⟩
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  decide +kernel
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 21822671457
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40f10fc4cfc00c3c303ff3c3d
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffe0fcbc3e33fbffe
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 69079457
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ce3f3bfce3fcbff2f0f43f2cfc83ce
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 88279457
noncomputable def c3632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf43f3d03cf7303d3c0f4cf3d3c3c430fc003c4c0fc000c3c030f03f3f0f1
noncomputable def c3632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c3fcf0c33c33c00ff003ccf0f33ce3cf3803f23fcf7ff3d0cf3bf3ce
noncomputable def c3632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c3632tl c3632tr
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3632t⟩
theorem c3632tl_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tl.values = true := by
  decide +kernel
theorem c3632tr_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tr.values = true := by
  decide +kernel
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c3632tl c3632tr (by decide +kernel) c3632tl_closed c3632tr_closed
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 101079457
noncomputable def c3633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00c3fef0f43f23ff80f133c4cfc00c3030f3f3cf1
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3633t⟩
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  decide +kernel
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 133079457
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c31f0f0cfc00c003cc0f3cfc
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef00c0cec338ccecfc8ff233cbcf20fcbff2
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 136279457
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1c3c703df3f303100c3c3c33f3c31
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce300cff2f3c83f2cfcbff2
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 152279457
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf7c3dc3c703d0cf7031f0c4cfc00c3c3cf3f00f1
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f338c03f00cff2ffc83f233cbcf2cfc8cce
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 165079457
noncomputable def c3637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c3f233cbcf233fbc3103c4cfc00c3c3cc0c7c3d
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3637t⟩
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  decide +kernel
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 168279457
noncomputable def c3638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c3f233cbcf233fbc3103c4cfc00c3c3cc0c7c3d
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3638t⟩
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  decide +kernel
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 4033879457
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fff2f00f3f2c0c83f23fc80fdc3c7c3df3f003030c0cfc03c70fd
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 5313879457
noncomputable def c3640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c3640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003f00cff2c0c83f2cfcbff2
noncomputable def c3640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3640tl c3640tr
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3640t⟩
theorem c3640tl_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640tl.values = true := by
  decide +kernel
theorem c3640tr_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640tr.values = true := by
  decide +kernel
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3640tl c3640tr (by decide +kernel) c3640tl_closed c3640tr_closed
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 9153879457
noncomputable def c3641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc3c403dc0f7cfc00c0c3033f00f1
noncomputable def c3641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fffc8c03f00f3f2c3f70320fc8ff2
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3641t⟩
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tl.values = true := by
  decide +kernel
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tr.values = true := by
  decide +kernel
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 11713879457
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc03003f00f000f003cfc8ff2ffc8c03
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 14273879457
noncomputable def c3643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcbc0330ff3f2f3f70320fc8ff2
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3643t⟩
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tl.values = true := by
  decide +kernel
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tr.values = true := by
  decide +kernel
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 16833879457
noncomputable def c3644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffff2f00cc3f0fcb3f2f3f7032f0c8ff2
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3644t⟩
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tl.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tr.values = true := by
  decide +kernel
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 18113879457
noncomputable def c3645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffff2f00f3f2c0c83f23fc80fdc3c7c3df3f003030c0cfc03c70fd
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3645t⟩
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  decide +kernel
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 20673879457
noncomputable def c3646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f00f1c3c70fc00c0c3003f0cfc
noncomputable def c3646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcbff2f00c3f203f70fdc0cb3f2
noncomputable def c3646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3646tl c3646tr
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3646t⟩
theorem c3646tl_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646tl.values = true := by
  decide +kernel
theorem c3646tr_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646tr.values = true := by
  decide +kernel
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3646tl c3646tr (by decide +kernel) c3646tl_closed c3646tr_closed
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 21953879457
noncomputable def c3647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffff2f00f3f2c0c83f23fc80fdc3c7c3df3f003030c0cfc03c70fd
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3647t⟩
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  decide +kernel
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 257879457
noncomputable def c3648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fff2cfc8ff2000f0f1f0f7cfc00c0cfc03c43f2
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3648t⟩
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  decide +kernel
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 389079457
noncomputable def c3649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc30c7c3130f3c3c00c003cc0f0cfc
noncomputable def c3649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0ce333bcce3fcbff2f0f43f2cfc80ce
noncomputable def c3649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3649tl c3649tr
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3649t⟩
theorem c3649tl_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tl.values = true := by
  decide +kernel
theorem c3649tr_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tr.values = true := by
  decide +kernel
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3649tl c3649tr (by decide +kernel) c3649tl_closed c3649tr_closed
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 392279457
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c403d30c7c3103c7c3c33f303c00c003c30f3cfc
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f0ce333bcce3fcbff2f0f43f2cfc80ce
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 405079457
noncomputable def c3651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f1033c4fcf1003c43cfcfc0c4f0f13fcf00f3c0fcf0f03c000c00f300ccf030fc
noncomputable def c3651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffc3fc00ff3c30ff3833ce03f38ffce00fc8f03d3fcf4fff1fcfc43ff1fffc4f0ce
noncomputable def c3651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c3651tl c3651tr
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3651t⟩
theorem c3651tl_closed : every (GhostNGram.checkLocal c3651M c3651S 2) c3651tl.values = true := by
  decide +kernel
theorem c3651tr_closed : every (GhostNGram.checkLocal c3651M c3651S 2) c3651tr.values = true := by
  decide +kernel
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 2) c3651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c3651tl c3651tr (by decide +kernel) c3651tl_closed c3651tr_closed
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 408279457
noncomputable def c3652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f10ffc4f0f103cc400f10cfc43f3c0c3f0333c000c0f03c03cf3f031
noncomputable def c3652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0ff00303f383fce3c30c03f23c3380f3d3c0f4333d033c833ce
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3652t⟩
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tl.values = true := by
  decide +kernel
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tr.values = true := by
  decide +kernel
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 421079457
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00fc3d0fc8cfe33f3c3100c0c3cf0f00f1
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 424279457
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00fc3d0fc8cfe33f3c3100c0c3cf0f00f1
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 449879457
noncomputable def c3655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c03f0f43f203c403033f0c3d
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3655t⟩
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  decide +kernel
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 517079457
noncomputable def c3656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c3656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef00c3cecf38fceffc8c0e0fcb3f23fcbc0e
noncomputable def c3656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3656tl c3656tr
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3656t⟩
theorem c3656tl_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656tl.values = true := by
  decide +kernel
theorem c3656tr_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656tr.values = true := by
  decide +kernel
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3656tl c3656tr (by decide +kernel) c3656tl_closed c3656tr_closed
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 520279457
noncomputable def c3657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c0f40f1c3c7c3dc0c7cfc00c7c3c00c0c3c33f3c31
noncomputable def c3657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00ccce303bc0ef33bff2003b3f2f3c83f23fcb00e
noncomputable def c3657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3657tl c3657tr
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3657t⟩
theorem c3657tl_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tl.values = true := by
  decide +kernel
theorem c3657tr_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tr.values = true := by
  decide +kernel
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3657tl c3657tr (by decide +kernel) c3657tl_closed c3657tr_closed
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 533079457
noncomputable def c3658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c43cfc3c0c4ff310f0f0033c000c00f300c0f030fc
noncomputable def c3658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f003fcf0c30ce0f33803ce00fc8f00e0f3c4f03d3fcf4ff0e
noncomputable def c3658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c3658tl c3658tr
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3658t⟩
theorem c3658tl_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658tl.values = true := by
  decide +kernel
theorem c3658tr_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658tr.values = true := by
  decide +kernel
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c3658tl c3658tr (by decide +kernel) c3658tl_closed c3658tr_closed
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 536279457
noncomputable def c3659tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc4f031030c4fc310c3f03cfc000c0303c0f0f00031
noncomputable def c3659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f200cf4f33d003c83c3d000f4303d3c0f4fc3d
noncomputable def c3659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3659tll c3659tlr
noncomputable def c3659trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c30ce0f33830033f038030e0c038f00e0f038f30e
noncomputable def c3659trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30c30ff0c30f30cf3030f00cfc03ff00ff303
noncomputable def c3659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c3659trl c3659trr
noncomputable def c3659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3659tl c3659tr
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c3659t⟩
theorem c3659tll_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tll.values = true := by
  decide +kernel
theorem c3659tlr_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tlr.values = true := by
  decide +kernel
theorem c3659tl_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3659tll c3659tlr (by decide +kernel) c3659tll_closed c3659tlr_closed
theorem c3659trl_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659trl.values = true := by
  decide +kernel
theorem c3659trr_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659trr.values = true := by
  decide +kernel
theorem c3659tr_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c3659trl c3659trr (by decide +kernel) c3659trl_closed c3659trr_closed
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3659tl c3659tr (by decide +kernel) c3659tl_closed c3659tr_closed
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 552279457
noncomputable def c3660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3ef0f8cfe03c7c3d00c0cfcf0c43f2
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3660t⟩
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  decide +kernel
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 558679457
noncomputable def c3661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0fbc3d00c0cfc03c43f2
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3661t⟩
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  decide +kernel
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 565079457
noncomputable def c3662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc3d0fc8c3ef3f00f100c00fc33f0c3d
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3662t⟩
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  decide +kernel
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 4417879457
noncomputable def c3663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1f0f7cfc00c0c3033f00f1
noncomputable def c3663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303cff2c0c83f2cfcbff2
noncomputable def c3663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3663tl c3663tr
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3663t⟩
theorem c3663tl_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663tl.values = true := by
  decide +kernel
theorem c3663tr_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663tr.values = true := by
  decide +kernel
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3663tl c3663tr (by decide +kernel) c3663tl_closed c3663tr_closed
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 5697879457
noncomputable def c3664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003c3f2000c0f100c0cfcf0f7003
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3664t⟩
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  decide +kernel
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 12097879457
noncomputable def c3665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03003cc0ff0f43f200c0cfc03c4003
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3665t⟩
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  decide +kernel
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 14657879457
noncomputable def c3666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0fcbc0303c7c3d00c3c3033f0cfd
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3666t⟩
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  decide +kernel
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 17217879457
noncomputable def c3667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c83f2f00fc3d33f4cfc00c3c3003c7cfd
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3667t⟩
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  decide +kernel
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 18497879457
noncomputable def c3668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330ffc3d00c0cfc03c43f2
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3668t⟩
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  decide +kernel
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 21057879457
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3d0fcbc03f3f00f100c00fc33f0c3d
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 22337879457
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0fcbc03f0f40fd00c0cfc03c4cfd
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 24897879457
noncomputable def c3671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fc0c003fff43f2f00fc3dfcf4ffc00c0cfc03c7cfd
noncomputable def c3671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c3671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3671tl c3671tr
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3671t⟩
theorem c3671tl_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tl.values = true := by
  decide +kernel
theorem c3671tr_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671tr.values = true := by
  decide +kernel
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3671tl c3671tr (by decide +kernel) c3671tl_closed c3671tr_closed
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 4545879457
noncomputable def c3672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcbc33303f3f2f3f70320fc8ff2
noncomputable def c3672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3672tl c3672tr
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3672t⟩
theorem c3672tl_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tl.values = true := by
  decide +kernel
theorem c3672tr_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tr.values = true := by
  decide +kernel
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3672tl c3672tr (by decide +kernel) c3672tl_closed c3672tr_closed
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 5825879457
noncomputable def c3673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303cff2f3f43f2cfcbff2
noncomputable def c3673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3673tl c3673tr
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3673t⟩
theorem c3673tl_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tl.values = true := by
  decide +kernel
theorem c3673tr_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tr.values = true := by
  decide +kernel
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3673tl c3673tr (by decide +kernel) c3673tl_closed c3673tr_closed
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 9665879457
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccfdf3f43f203c4c3d00c3c3033f3c3d
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 12225879457
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfcfd0fcbc3303f40f1f0f7c3000c0c3033f0cfd
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 14785879457
noncomputable def c3676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3303c7c3d00c3c3033f0cfd
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3676t⟩
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  decide +kernel
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 17345879457
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 18625879457
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3303c7c3d00c3c3033f0cfd
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 21185879457
noncomputable def c3679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fccfdf3f43f2f3f00f100c3c3033f3c3d
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3679t⟩
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  decide +kernel
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 22465879457
noncomputable def c3680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3303c7c3d00c3c3033f0cfd
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3680t⟩
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  decide +kernel
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 25025879457
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 773079457
noncomputable def c3682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4cfc00c003cc0f3cfc
noncomputable def c3682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c338ccef33bff20fcb3f23fc80ce
noncomputable def c3682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3682tl c3682tr
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3682t⟩
theorem c3682tl_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tl.values = true := by
  decide +kernel
theorem c3682tr_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tr.values = true := by
  decide +kernel
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3682tl c3682tr (by decide +kernel) c3682tl_closed c3682tr_closed
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 776279457
noncomputable def c3683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cfff2cfc8ff2333bc3dc3c703df0c403033f3cfc03c43f2
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3683t⟩
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  decide +kernel
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 792279457
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3383f2333bc333cf7c3d0cf7c3100c0cfc03c7f3d
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 805079457
noncomputable def c3685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233fbcfef0c40f100c3c3c33f3c3d
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3685t⟩
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  decide +kernel
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 808279457
noncomputable def c3686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330fc8cfef3f80f100c0cfcf0c7c3d
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3686t⟩
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  decide +kernel
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 4673879457
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1f0f40fd33f3cfc00c0c30f0c00f1
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2f0ccc0f0fcb3f2f3f7032f0c8ff2
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 5953879457
noncomputable def c3688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7cfc00c3c3033f00f1
noncomputable def c3688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0ccff2f0c83f2cfcbff2
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3688t⟩
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tl.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tr.values = true := by
  decide +kernel
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 9793879457
noncomputable def c3689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3689t⟩
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  decide +kernel
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 12353879457
noncomputable def c3690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfc320fcbc33f3f7c3d33f4cfc00c3c3003c4c32
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3690t⟩
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  decide +kernel
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 14913879457
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 17473879457
noncomputable def c3692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3692t⟩
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  decide +kernel
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 18753879457
noncomputable def c3693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3693t⟩
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  decide +kernel
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 21313879457
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff3f7c320fc80f1f0f4cfc00c3c30f3f0cfd
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 22593879457
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 897879457
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcbc3303c403033f3c3d
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 1025879457
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c33f0f43f2f3f003033f00f1
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 4929879457
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcbc33303f3f2f3f70320fc8ff2
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 10049879457
noncomputable def c3699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfd0fcbc3330f7c3d00c0cfc03c4cfd
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3699t⟩
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  decide +kernel
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 12609879457
noncomputable def c3700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003ccfdf3f40f100c0cfcf0f43f2
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3700t⟩
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  decide +kernel
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 15169879457
noncomputable def c3701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3303c7c3d00c3c3033f0cfd
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3701t⟩
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  decide +kernel
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 17729879457
noncomputable def c3702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f203c7c3d00c3c3033f0cfd
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3702t⟩
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  decide +kernel
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 19009879457
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f2f0cfc3d00c0cfc03c4cfd
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 21569879457
noncomputable def c3704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3303c7c3d00c0cfcf3f0cfd
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3704t⟩
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  decide +kernel
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 22849879457
noncomputable def c3705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f2f0cfc3d00c0cfc03c4cfd
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3705t⟩
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  decide +kernel
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 25409879457
noncomputable def c3706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f40f100c0cfc3ff03f1
noncomputable def c3706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3706t⟩
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tl.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tr.values = true := by
  decide +kernel
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 1157079457
noncomputable def c3707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c40f1c3c4cfc00c003cc0f3cfc
noncomputable def c3707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef3380cecfc8ff2ffcb0ce
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3707t⟩
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tl.values = true := by
  decide +kernel
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tr.values = true := by
  decide +kernel
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 1160279457
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200f703df0f40f100c0cfcf3f30f1
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30cf0ce3fcbff20338cce
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 1173079457
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f13cfc40cf1003c4f0f13f3c43f3c0c3f0333c000c00f3003cf03cfc
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff30ff38ffcefc0ccf0ce0cf38ff3d3ffc4f03d00fc80fce
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 2) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 2) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 2) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 1176279457
noncomputable def c3710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4fff13c0f4333d03cc400f1000c03f3c0c3f0f3f1
noncomputable def c3710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3fc0ccf0f30cfcc0fce00fc8f0ce0cf383fce
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3710t⟩
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710tl.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710tr.values = true := by
  decide +kernel
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 2) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 1189079457
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233fbcfef0c40f100c3c3c33f3c3d
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 1192279457
noncomputable def c3712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3d00c0cfc03c43f2
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3712t⟩
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  decide +kernel
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 3777879457
noncomputable def c3713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200f703df0f40f100c0cfcf3f30f1
noncomputable def c3713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc333fcbff230cc0cf
noncomputable def c3713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3713tl c3713tr
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3713t⟩
theorem c3713tl_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tl.values = true := by
  decide +kernel
theorem c3713tr_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tr.values = true := by
  decide +kernel
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3713tl c3713tr (by decide +kernel) c3713tl_closed c3713tr_closed
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 6337879457
noncomputable def c3714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f1f0f4ffc00c0cfcf3f3ffc
noncomputable def c3714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033f0cfff20fcb3f23fc8033
noncomputable def c3714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3714tll c3714tlr
noncomputable def c3714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff3003f3f333cfcf30fccff3
noncomputable def c3714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c3714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c3714trl c3714trr
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3714t⟩
theorem c3714tll_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tll.values = true := by
  decide +kernel
theorem c3714tlr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tlr.values = true := by
  decide +kernel
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3714tll c3714tlr (by decide +kernel) c3714tll_closed c3714tlr_closed
theorem c3714trl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714trl.values = true := by
  decide +kernel
theorem c3714trr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714trr.values = true := by
  decide +kernel
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c3714trl c3714trr (by decide +kernel) c3714trl_closed c3714trr_closed
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 12737879457
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3303cc033fff43f2f0cfc3dfcf4ffc00c0cfc03c7cfd
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00f0fcfff3303cf0f
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 16577879457
noncomputable def c3716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc3d00c0cfc03c43f2
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3716t⟩
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  decide +kernel
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 19137879457
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffc3d00c0cfc03c43f2
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 21697879457
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c3303c4ffcfff3cfc00c0cfc0ff3c3d
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 22977879457
noncomputable def c3719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffd0fcbc33f0f43fd00c0cfc03c4ffd
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3719t⟩
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  decide +kernel
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 25537879457
noncomputable def c3720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc3f2f3f7ffd03c403033f0ffcf0f7c33
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3720t⟩
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  decide +kernel
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 1895457
noncomputable def c3721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c3d0fc803033f00f1
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3721t⟩
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721t.values = true := by
  decide +kernel
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 1903457
noncomputable def c3722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43f2f3f43fd3ff43f1f0f4ffc00c0cfc03c4cfd
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3722t⟩
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722t.values = true := by
  decide +kernel
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 3854711457
noncomputable def c3723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1f0f7cfc00c0c3033f00f1
noncomputable def c3723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff200c83f2cfcbff2
noncomputable def c3723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3723tl c3723tr
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3723t⟩
theorem c3723tl_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723tl.values = true := by
  decide +kernel
theorem c3723tr_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723tr.values = true := by
  decide +kernel
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3723tl c3723tr (by decide +kernel) c3723tl_closed c3723tr_closed
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 1310711457
noncomputable def c3724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830f0fcbcfdfff4cce0fc4ffc03c43f000c00f033f3c3d
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3724t⟩
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  decide +kernel
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 2590711457
noncomputable def c3725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fc8cce03c403033f3c3d
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3725t⟩
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  decide +kernel
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 3870711457
noncomputable def c3726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20fc8ccef0c40f100c0c3c33f3c3d
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3726t⟩
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  decide +kernel
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 7710711457
noncomputable def c3727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2333bc3d00c0cfc03c7f3d
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3727t⟩
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  decide +kernel
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 8990711457
noncomputable def c3728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8cce3f3bffdf0f7f3df3f40f2
noncomputable def c3728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3728tl c3728tr
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3728t⟩
theorem c3728tl_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tl.values = true := by
  decide +kernel
theorem c3728tr_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tr.values = true := by
  decide +kernel
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3728tl c3728tr (by decide +kernel) c3728tl_closed c3728tr_closed
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 10270711457
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333830f03f40320fc80f1f0f4f3000c0c3033f3f3d
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 14110711457
noncomputable def c3730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f0fc83fdfff4ccef0f4ffc03c4ff000c0cf033f3cfd
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3730t⟩
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  decide +kernel
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 16670711457
noncomputable def c3731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3383f2333833f33c80f1f0f4cfc00c3c3cf0c7cf2
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3731t⟩
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  decide +kernel
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 20510711457
noncomputable def c3732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f0fcbcfdfff4ccef0f40f10fc4cfc00c00f03ff3f3d
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3732t⟩
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  decide +kernel
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 21790711457
noncomputable def c3733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f2333bc3d00c0cfc03c7f3d
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3733t⟩
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  decide +kernel
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 23070711457
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c0c3c3cf0ffc
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bffdf0f7f3df3f40f2
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 3886711457
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1f0f7cfc00c0c3033f00f1
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2c0c83f2cfcbff2
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 2622711457
noncomputable def c3736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f233fbc3d00c0cfc03c40fd
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3736t⟩
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  decide +kernel
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 7742711457
noncomputable def c3737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f3c3f2f3f7ffd33f80f1f0f4cfc00c03303ff3f3d
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  decide +kernel
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 9022711457
noncomputable def c3738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc40f133f0ffc00c0c3c3cf3c31
noncomputable def c3738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc8cfe3ffbffdf0f7f3df3f40f2
noncomputable def c3738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3738tl c3738tr
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3738t⟩
theorem c3738tl_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tl.values = true := by
  decide +kernel
theorem c3738tr_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tr.values = true := by
  decide +kernel
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3738tl c3738tr (by decide +kernel) c3738tl_closed c3738tr_closed
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
