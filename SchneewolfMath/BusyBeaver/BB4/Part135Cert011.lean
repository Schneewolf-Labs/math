import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1489M : Machine 4 := unpackMachine4 846651377
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fd03070c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf30e3c3b0333cc8c0e30c8332ccc830e
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 238651377
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3f70c103f43fdf330c0c3330cf000c0c30f3c00c1
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c03c0fbf3200fb332c0c83323cc833e
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 878651377
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc33ef0ccc3ef0c8332f0fbcfd0304cfdf030030f0c0cf033303fd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 206651457
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0307cfcf0070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003fccb3323cc8c0e00c8ffdfff43fd33f7cfdcff4332
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 270651457
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c1c307c3c33f0cf000c3c30f3c3cfc
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003fcc8c0ef038332ccc8ffd0ff73fdfff4f32
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 846651457
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c1c307c3c33f0cf000c3c30f3c3cfc
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0333ccbf323038c320cc8ffd0ff73fdfff7332
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 910651457
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70c1f0040c1f0f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33303bc0ec0cf3323ccbffdcff4ffd0ccbf32
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1310651457
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa80034bcaa658be2ec229880004bc00258be2ec229912f8bb0aa644be2ec229962f8bb0aa640012ec000380037908a640012ec2a98800048c00000000602a9580001808a560001e4000912f8bb0
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1bea7400062efa9d0000000c806a95df177e04c520000804154800058d000f7c5df8229580977e0aa56025df82a98df174bcaa62025d2f2298df174bc002b7c5d2f2295df177e0
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399235772) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154e2f85dd05524be1775314e2f85dd4c520011775314df17c4905537c5f12531492f85dd0552025f124154e2ef8ad4c52025f12415492ef8ad4c52003e2b531492ef8ad4c538bbe2b40005f17c49
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5537c3251c0005f0c9570552023251c00ae2f86264c52023251d314df0c9478a638be189aa9892f8626002a4be189aa98800462600018be0e0a29880046268a624be189aa98e2f8626
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91402287277) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x18be097c5f17012e00100018000), (unpackWindows 6 3 5 0xad5318a620aa53148000), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399235772) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91402287277) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 2590651457
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x307c3d0007001f004c3cf0f3c3000c0c3033c0cfc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f303bc0e003cc32f0c83fd33f7cfd00c8332
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 3870651457
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f70c1f0040c1f0f4cfc30f3c3c33c003030c3c30f3c3cfc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc0efcc8c0e003f332c0c8332fff43fdcff4ffd00c8f32
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 7710651457
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f8751a90003ba83890002e4751a92e99800048c00000000602e9580001800001c7506000038003890
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d3c7516340003a8320105d200016353348000201002eea0d312e95bb8edd0ba66ee393b00000003201
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087021252) c1499tll c1499tlr
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xee3a97c174808ea4f05d3cc3a93c00b91dc736ba660011c9ae99bb98726002f8771cd8000006438205da023b944176f30ee514cd247730e40005071b9d05d2000e6b4174f1db9ad4cd387730e40005064382
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 465821) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x187708ee3b98e3a8ee3b987008e0008ea0c0018000), (unpackWindows 4 3 5 0x2f74cc1748000), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087021252) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 465821) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 8990651457
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d0007c010304c3cf0f3c3000c0c3033c0cfc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc0ef03800f0ff403203f4cfdf3f4332
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 10270651457
noncomputable def c1501tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf6b33320003b24ccc8000f2b33320003800379000000000602a958000180aa62000123000a80034bc
noncomputable def c1501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16666a74000006fa9d00012666a740000003201002b2b3139000adacc4e44c520000804154800058d
noncomputable def c1501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2871313636) c1501tll c1501tlr
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b3255c000324c95700012b3255c00adad6626002ac95989800acad66260552023251ea98800462600012648e08000599238205536b5acc41549192b310552c95acc4154cad6b3100000190e0800a9192626
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91402287277) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16b5a56b325623256b32566324c011800100018000), (unpackWindows 4 3 5 0x2b54c41548000), c1501t⟩
theorem c1501tll_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tll.values = true := by
  decide +kernel
theorem c1501tlr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tlr.values = true := by
  decide +kernel
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2871313636) c1501tll c1501tlr (by decide +kernel) c1501tll_closed c1501tlr_closed
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91402287277) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 14110651457
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cfcf0040c133c0c3c00c0c30f0c3c3c
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30fc33233f7cfd0ff4c0e
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 16670651457
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f7c3c00c3c3033c0cfc
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30fc3320ff4c32f0c8c0e
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 20510651457
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c010304ffc33f3cfcfff0ff0f0f00f000c3c3033c00fc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f303bc0e00fc3fdfff4cfd30f7c3df3f4332
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 21790651457
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33f3c010304c3c00c3c3033c3c3c
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30fc33233f7cfd0ff4c0e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 23070651457
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552000e2b407d9193c310552000163531480002010000000c804000006fa9d000f3c3377000a80034bc000ec9b3732a98800048c00000000602a958000180000e000de40003e30cddc
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552023271c000326c9d700013c32e7c003cf1866e000f8c619b8000630cb9f002a464d8980006197382aa620011898000006438201f73c630c407de318c310001364ce08003b27866e
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33741573169) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c6278c327823278c32786326c011800100018000), (unpackWindows 5 3 5 0x15aa620aa40038000), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33741573169) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 238651457
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd0307cfcf0070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03fccb3323cc8c3ec0c8ffdfff43fd33f7cfdcff4332
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 302651457
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70c1f0040c1f0f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0330fbc3e000f3323ccbffdcff4ffd0ccbf32
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 878651457
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0fbc32f3f43fd0ccbc3df0040c1f0f0030f0c0cf033f0cfd
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 942651457
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e0ff4cfdf3f43320304cfcf004cf000c3c30f0f3c3d
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 2622651457
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f703df0f70c1f0040c100f4cfc30f3c3c33c003030c3c30f3c3cfc
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc3efcc8c3e033f332fff4332cff4cfdf3f43fd3ff4f32
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 7742651457
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2fc7d1a9269980004c49a67c7d1a92e9991f46a4002e47d1a92e99f1f46a4000efa0e24269c8000890000e000e24000071f418000000000602e958000180ba66000123269991f46a4
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174f1f458d000001c6e740003e832014cd20000804000000320105d20001636e99bf8f4ec9a72023e3c2699bf8f4c4002efa0d312699808f4c4ba56fe3f74269cbf8f8f0
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087021252) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1334f1f19e500000190e0933480119e54cdafe3f944176bf8fe514cd247c6795334f1fccbd4cda023f9453348004cbd05d2000e6b4174f1fb9ad4cd247f32f4176808fe51
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174bf8fa4f0000fe3e97c174808fa4f002fc7f1ed9334808fa4f4cd2fe3e93c00b91fc7b69a67c7f1eda69991fc7b69a660011e9ae9980047a6ba6647f1edae99f1fc7b6
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84296578) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84351901) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x71fc23f9c7d1fc7808f0008fa0c0018000), (unpackWindows 6 3 5 0xbdd339a660ba53348000), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087021252) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84296578) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84351901) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 9022651457
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c33c3cf030f0f3000c0c30f0c3f30
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c01fcf0cfcf3f0301
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fd0cf4f3dfcf4cfd
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf3e0cc8c3ef0fbf3e
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 10302651457
noncomputable def c1514tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a6ed937322a9bb64dcc88a6e0237322a9b808dcc8000ed93732000380037908a6200012f2a98800048c00000000602a9580001808a6e0001e4000a80034bc
noncomputable def c1514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15480038ad4c520012ed4154800058d000001bea7400049b9a9d002ad9353913148000201aa620235392298b64d4e4aa62d9353900000003201
noncomputable def c1514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399194852) c1514tll c1514tlr
noncomputable def c1514trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49b23828a620011a99314c9b98dd055326e637400000643824c52003e37531491b98dd055246caed5314c9b2bb5055326caed415491b98dd
noncomputable def c1514trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x154b64d9470000d93655d314808d9470552023651d314b64d9478a6326c9a9aa98c9b26a68a6246c9a9aa9891b26a6002a46c9a9800ac9b26a6
noncomputable def c1514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927154448038) c1514trl c1514trr
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311191542709) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126c88d9364d011a00100018000), (unpackWindows 6 3 5 0xad5318a620aa53148000), c1514t⟩
theorem c1514tll_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tll.values = true := by
  decide +kernel
theorem c1514tlr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tlr.values = true := by
  decide +kernel
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399194852) c1514tll c1514tlr (by decide +kernel) c1514tll_closed c1514tlr_closed
theorem c1514trl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trl.values = true := by
  decide +kernel
theorem c1514trr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trr.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927154448038) c1514trl c1514trr (by decide +kernel) c1514trl_closed c1514trr_closed
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311191542709) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 14142651457
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33f3c010304c3c00c3c3033c3c3c
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f43fd0ccbc3e
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15422651457
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c130f7c3c00c3c3033c0cfc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f43fd0ccbc3e
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 16702651457
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010307c3c00c3c3033c0cfc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f43fd0ccbc3e
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 20542651457
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c010304ffcf3f03fcfff0ff0f0f0cf000c3c300fc0cfc
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03fcffdfff7cfdf0f4cfd0ff4332
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21822651457
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c13ff3ffcf007c3c33f0cf000c3c303fc3cfc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0f80ff3ff7ffd33f7cfd0ff4332
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 23102651457
noncomputable def c1520tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed9b773000a80034bc3ef202377333bc808ddcccef20001e40003800379000000000602a958000180aa6200012333b880004bc
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f646cf2d4000006fa9d0552000e2b779d8004cb5dc5200008040000003201cef2d9b7730003b66dddc4c520000804154800058d
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081449307596) c1520tll c1520tlr
noncomputable def c1520trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef246cdbbaa9880046a6cee20011a9800a91b36a600000190e080004db338201f736cf2d779dcdb3cb5de76003e3940004db7382
noncomputable def c1520trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x379db66d9e7de76023671c000366d9d701f6d9b679c000366db9f000f36cdbb8fbccdb36eecef336cdbb8154808d9c7
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555311957742) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821868367029) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136cc8d9b66d011a00100018000), (unpackWindows 10 3 5 0x379d80fbcef27de400ae771aa620aa40038000), c1520t⟩
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  decide +kernel
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081449307596) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555311957742) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821868367029) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 78651477
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304cfc00c0cf0f3c3cfc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ff32f03b3323ff7ffd0cc8f32
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 142651477
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307cfc00070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0033cc8332cccbf32c0cbffd00cb3fdf3f43fd3ff7c32
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 206651477
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00cf320ccb332fccbffd00cb3fdf3f43fd3ff7c32
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 270651477
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4cfc00c0cf0f3c3cfc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000cf32fff4332cccbf32
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 398651477
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c332f0383fd33f7cfdf0c80c1f0f0cfc33c003030c3c3030f00fd
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 462651477
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010304cfc0004c0133c0c3c00c0c30f0c3c3c
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c00e303bc0e00cbc3233f7cfd0ff4332
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 526651477
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003f0c83fd30c833233f4cfc0304cf000c3c30f0f3cfd
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 718651477
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033ccc8f32fccbffdf0cb3fdf3f43fd3ff4332
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 782651477
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fd33f3cfc00c0cf0f3c0c01
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf00ef0380333ccbf32fff4332ccc800e
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 846651477
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cfc03070c1f3c3c3c00c3c3033c0cfc
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cf3323ccbf3230cbc32cff4ffdfff4332
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 910651477
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4cfc00c0cf0f3c3cfc
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f03b03330ccf32fff4332cccbf32
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 1038651477
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0333ff7ffd0ccbcfc0307cf000c0cf033f03fd
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1166651477
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0e0cc83fdf0c8cf233f4cfc0304cf000c3c30f0f3cfd
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 7710651477
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3c33f003c00c3c3033c0c3c
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303fc32f3f43fd30c8332
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 8990651477
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4cfc030403d33c0c3c00c0c30f0c3c3c
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccbc0e303c3fd03f4cfdf3f7c32
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 20510651477
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc00fc00c00f033c0cfc
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fff3803f30fff0e303bc0e3c3bcce
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 21790651477
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0e30ffc32f3f43fd0cc80fd33f00c130f0030f0c0cf0f0f0cfd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 110651477
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f4cc103070c1f304cfcc0f3c3c33c0030c0c3c30f3c3cfc
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3e0cfb33efcfbf32ccc8f32f0c8ffdfff4c320ccbc3e
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 174651477
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c030ccbc3e30cbcfd0ff7c320304cfcc004cf000c3c30f0f0cfd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 238651477
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00cf320ccb332fccbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 302651477
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4cfc00c0cf0f3c3cfc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f8003c00cf32fff4332cccbf32
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 430651477
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f0cbcfd0ff43320307c3c33f0cf000c3c3030f0cfd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 494651477
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c030ccbc3e0ff4cfdf3f7c3230f4cfc0304cf000c3c30f0f3c3d
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 558651477
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc8c3ef0f80c100c0cf033f03fd
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 750651477
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 814651477
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33230fbc3ef0040c100c0cf033f03fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 878651477
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 942651477
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc332f0f80c100c0cf033f03fd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 1070651477
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff4332f0fbcfc00c0cf033f00c1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 1134651477
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 7742651477
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13cf3f3c33f3c3c00c3c3033c033c
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cbc3e333c332f3f43fdf0c8cf2
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 9022651477
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332f0f80c100c0cf033f033d
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 20542651477
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc0304ff000c0cf00fc0cfc
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0fffcfe0ccbc3e33f8ffe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 21822651477
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc332f0f80c100c0cf033f03fd
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 1288251497
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f3c0cfc00c303033c3cfc
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0c38f0efc38f323ff7ffd0ccbf32
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 1310651497
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f03cfc0f3c3c3f0f3fc3c0f00c3c00330000c3c03003cc3ccf0
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0fc38f00f0303c03fd00cc8f3c13c3040cc13ff04330e
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1317051497
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307cfc0307cf000c303033c0cfc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cf3efcf83320ff4ffdfff433e
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1320251497
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef03c33e0ff43323cf80c13304cf000c303033f3cc1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 1339451497
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc00307c3f0f3fc030fc0c3c3ccf0000c3c030f03c03cf0
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c3f3e033f8f00f00cc803f23cf04ffc100ff4333e
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 2753851497
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307cfcc0070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f3cc8332cccbf3230cbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 3393851497
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0ccbc3330cbcfd0ff7c320304cfcc004cf000c3c30f0f0cfd
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 3969851497
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0307cfcc0070c1f0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f3cc8332cccbf3230cbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 4033851497
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cfc03070c1f3c0c3c00c0c3033c0cfc
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf32fccbc03c0c8332cff4ffdfff7332
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 4097851497
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c3c33f0cf000c0c30f3c3cfc
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03ff32000f0030ccb3323ff7ffdc0c8f32
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 4225851497
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f4cfcf3f00c1f3c0c3c00c0c3033c3c3c
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3323ccbf32fff70320ff73fd3ff4332
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 4289851497
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc307cfc0304c3df0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03cf320ccb332fcc8ffdfff43fd33f7cfdcff7032
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 4417851497
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cfc03070c1f3c0c3c00c0c3033c0cfc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cf32fccbc03c0c8332cff4ffdfff7332
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 4545851497
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 4673851497
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03cf320ccb332fccbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 4737851497
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cfc03070c1f3c0c3c00c0c3033c0cfc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf32fccbc33c0c8332cff4ffdfff7332
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 4865851497
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cfc03070c1f3c0c3c00c0c3033c0cfc
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf32fccbc33c0c8332cff4ffdfff7332
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 4929851497
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3f00c1c304c3cf0f0cf000c0c30f3c0cfc
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 5185851497
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c1c304cfc00c0cf0f3c3cfc
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff32c00f3323ff7ffd0cc8f32
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 5313851497
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03070c103f4c3c33f0cf000c0c30f3c3cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cf32fccb003c0c83323ff7ffd00cb332
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 5505851497
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003f00c3fd33f7cfd0cc80c1f0f0cfc33c003030c3c3030f00fd
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 5953851497
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03cf32fccb033f0c83323ff7ffd30cb332
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 6145851497
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc0f3ff7ffd0ccbcfc0307cf000c0cf033f03fd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 7873851497
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f4cfcf3f00c1f3c0c3c00c0c3033c3c3c
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3323ccbf32fff70320ff73fd3ff4332
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 7937851497
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7cfc03070c130f3c3c00c0cf0f3c0cfc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003c00fc03ccc8f323ff7ffd0ccbf32
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 8257851497
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc030cc8c03003ccfc030403c00c0cf030f03fd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 8513851497
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff0cbcfd0ff43320307c3c33f0cf000c3c3030f0cfd
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8897851497
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff433233f0ffc0304c3c0cf0cf000c03303fc0f3c
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 9153851497
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc307cfc0304c3df0f3cf030f3c3000c0c3033c0cfc
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03cf320ccb332fcc8ffdfff43fd33f7cfdcff7032
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 9217851497
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03070c130f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0ffcc8003c00c332ccc8ffd0ff73fdfff4f32
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 9537851497
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0f0cfc0304cf000c0c30f0c0c3c
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccbc03303fcfdf0f40fd33f43fd
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 9793851497
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0ccbc330ff4cfdf3f7c3230f4cfc0304cf000c3c30f0f3c3d
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 10177851497
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc0304c3df3c3c3c00c3c3033c0cfc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c332f0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 10245051497
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03073f03fc0cfcc3c0cf000c303003c03f0
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ef03fccf0cc8c0e0f04fc10ff430e
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 10280251497
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff433230fbc0100c0cf033f00c1
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 10293051497
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03043c13fc00fc00c00f033c0cfc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00f8c3e3cfbc0f
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 10299451497
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230f80fe03043fd00c0cf033f0332
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 10302651497
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8c3ef03c0c100c0cf033f03fd
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 11585851497
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f03043fd00c0cf033f0332
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 11713851497
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3f70c103f43fdf3f0c3c33f0cf000c0c30f3c00c1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003cc03f00f00f000cf32fcc833200cb032cccb003
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 11905851497
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f03043fd00c0cf033f0332
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 11969851497
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cfc00040c133c0c3c00c0c30f0c3c3c
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03003cc0f00c833233f7cfd0ff4003
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 12353851497
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7c3c00c3c3033c0cfc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03330cbc320ccbc33
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 12545851497
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c10f04ff000c00f033c0cfc
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 12609851497
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03043fd00c0cf033f0332
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 14273851497
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3fccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 14913851497
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 15400251497
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33230fbc3ef0040c100c0cf033f03fd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 15413051497
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3e0ff4332f0fbcfcf0040fc00c0cf033f00c1
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 16769851497
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0ccbc0330cbcfd0ff7c320304cfcc004cf000c3c30f0f0cfd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 16833851497
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c133f3cfcc307cf030f3c3000c0c3033c3c3c
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fcf320ccb332fccbffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 16897851497
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03070c133f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fff32000f0030ccb3323ff7ffdf0c8f32
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 17025851497
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3ff0cbcfd0ff43320307c3c33f0cf000c3c3030f0cfd
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 17089851497
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0ccbc030ff4cfdf3f7c3230f4cfc0304cf000c3c30f0f3c3d
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 17217851497
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0cc83fdf0cbc0333f4cfc0304cf000c3c30f0f3cfd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 17345851497
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 17473851497
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 17537851497
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 17665851497
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff0cbcfd0ff43320304cfcf3f0cf000c3c30f0f0cfd
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 17729851497
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 18113851497
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cfc03070c1f3c0c3c00c0c3033c0cfc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcf32fccbc03c0c8332cff4ffdfff7332
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 18753851497
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 20481851497
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0ff433233f003033c00c1
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 21953851497
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3f00c1c304c3cf0f0cf000c0c30f3c0cfc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3fccc8f32fccbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 22017851497
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40c1c304cfdf0f0cfc00c0cf0f3c3cfc
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc003c00fc03ccc8f323ff7ffd0ccbf32
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 22337851497
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0ccbcfd0ff7c0303f4cfc0304c3c00c0cf0f0f0cfd
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 22593851497
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc32f3f43fd0cc8cfc0304cf000c3c30f0f0cfd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 22977851497
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3323ff7ffdf0cfcfd0304cfd33f003033c3c3cf3f03fd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 23064251497
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff433233380c100c0cf033f033d
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 23086651497
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33233f80c100c0cf033f03fd
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 23093051497
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc0304ff000c0cf00fc0cfc
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe0cc8cfe0ffbc3f
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 23096251497
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33233f80c100c0cf033f03fd
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 23099451497
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0ff83f233f8ffe0ff4ffc0304ff000c0cf033f0332
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 23102651497
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3ff83f233fbc3f0ff4ffc0304ff000c0cf033f0332
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 24385851497
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0ff0ffc03040fc00c0cf03fc0cfc
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 24705851497
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4ffc0304ff000c033033c0cfc
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 24769851497
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43010304c3df3f0ffc3cf3f3c33f3ffc
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fffd00c8332f3f43fdfcf40fd33f4ffd
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff30c3c3ff0ccff
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 24833851497
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff0ff4ffc0304ff000c0cf033f0332
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 25089851497
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc80ff300ff433fd0fff4f3fc3fff030fc000c030f03c3f000c1
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 25345851497
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304ff000c0cf00fc0cfc
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0cc83f3f0ffcff
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 25409851497
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc3fd03043c133f003033c0ff03ff0332
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 25473851497
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 5313851597
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0320cc800f03f4cfc0304cf000c0c3030f03fd
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 5953851597
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff4cfd03070c10ff7c3c33f0cf000c3c30f3c3cfc
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3c00fc03cf320ccb33200cc0cf
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 18113851597
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdc3f70c103f43fdf3f0c3c33f0cf000c0c30f3c00c1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffc0330fcf320ccb332fcc80ff
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 18305851597
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0ffc0330fc0ff0ff4cfc0304c3c00c0cf0f0f0332
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 18753851597
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfff3ffc33f0c8332f0ffcfd0304cfdf0f0030f0c0cf033f03fd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 18945851597
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0cc80c10ff4cfc00c0cf0f3f3c33
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 11459217
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010304cf000c0c30f3c30c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3323ccbf32fff70320ff73fd3ff4332
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 78659217
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0040c100c0cf0f3c30c1
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003fcc8c0ef03b3323ff7ffd0cc8f32
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 206659217
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010304cf000c0c30f3c30c1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b0033ccbf3230380320cc8ffd0ff73fdfff7332
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
