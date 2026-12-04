import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def c1485M : Machine 4 := unpackMachine4 20736439357
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f403fd00cf40f31003c40f3d03f3000cc00f3033f0000c030f00ffc00331
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfff0fffcc3ff303fc30ff0cffc3fc3300fc30c30330803c20cf0c303f
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 21184439357
noncomputable def c1486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33f0c0330cccf3c3ff000c3c30fcc3c0c
noncomputable def c1486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f433d3cf7f3d00f4c3dff3033103c7c3d
noncomputable def c1486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1486tll c1486tlr
noncomputable def c1486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33fff40c2f3f43fd3ff43c2
noncomputable def c1486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c1486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1486trl c1486trr
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tll_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tll.values = true := by
  decide +kernel
theorem c1486tlr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tlr.values = true := by
  decide +kernel
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1486tll c1486tlr (by decide +kernel) c1486tll_closed c1486tlr_closed
theorem c1486trl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486trl.values = true := by
  decide +kernel
theorem c1486trr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486trr.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1486trl c1486trr (by decide +kernel) c1486trl_closed c1486trr_closed
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 21376439357
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f403d0cf4f3df33033100c00cc33300f1
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3f3ccff330f08c33f0cccf3
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 20480439377
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c083c203c403003300fd
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 20544439397
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c3fd0f08c3f0fc43cc03c43f000c00f003300fd
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 20608439397
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0830303c403003300fd
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 20672439397
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00803d03f70fd00c40f100c00ccc3330f1
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0f3033c0cfc2c3083c2cf08c03
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 20736439397
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f40cc00c00f00fc03cc
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f0c0c0c30f0cc3f
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 21184439397
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3330ff43c230fc3cc03c4ff000c0cf003300fd
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 21312439397
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02330b03d03f70fdc0c40f100c00ccc3330f1
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3333ccff33ff08c330f0b3c23f08333
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 21376439397
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0f080f10fc40fd33303cc00c00f00330fcc
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f33ccff330fcf3f
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 20480439437
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f40fd33f43c2f3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 20672439457
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403d30f40fd00c40f100c00fcc3f30f1
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff08c03f00f3c2030b0c20f08fc2
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 20736439457
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003f00ffc2cf08fc2000f0fd30f40fd03c403003f30fcc3c43c2
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 21056439457
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f00cc3d00c00fc03c40fd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 21184439457
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f40fd33f43c230f7cfc03c40fc00c3c3033f3c3d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 21312439457
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d30f40fdc0c40f100c00fcc3f30f1
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff08c33f0cf3c2330bcc20f08fc2
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 21696439457
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3c203f4cfdf3f7c33
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 20483639477
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c230383ce03c4cf100c303003f00fd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 20509239477
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff43fc00c00f003f00f1
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cfcf3f33fc03f3c38cce3f38c3f
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 20515639477
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fbcfd0f0bc3e03f7cfc03c40fc00c3c3033f0cfd
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 20531639477
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 20534839477
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 20538039477
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03f80fd00c00fc03c43c2
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 20541239477
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f43fc00c03f003f00f1
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f30f8cfe3ff80ff
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 20480439497
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 20480439537
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff43c230fc0f10fc40fc00c03f00ff00fd
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 20480439557
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fd0f08c3f03c43f100c00fc0ff00fd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 20480439577
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 20544439597
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 20608439597
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 20736439597
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff03f40f10fc40fc00c03f00ff03fd
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 20992439597
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30c083c230fc3f103f43fc00c00fc03c43fd
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 21184439597
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f30ff43c230fc3f13ff00f133f00300fc00fc0ff00fd
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21248439597
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc40fd33f03fc00c03f003f0ffc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f3ff43c20fcccff
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 21376439597
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 21632439597
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21760439217
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c230fc03003c40fd
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 23043639237
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403000300fd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 23043639337
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403000300fd
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 23043639437
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203380f100c0c3000f00fd
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 23043639457
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203380f100c003c30c40fd
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 23043639537
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0ce0ff43c20f383f10ff00f100f003003c03f003f00fd
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 23043639557
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403000f00fd
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23110839217
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc3c203383ce33c403d00c303003c40fd
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 23750839217
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0f40fdc3f70f100c3c3003c403d
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330ff0cecf08fc20338cce
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 23114039217
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0f38c0300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 23754039217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x203080fdc3f4cfd03c70f100c3c3000c403d
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff0ce3338c33003b00e0f0b3c23f080ce
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 23117239217
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff300c0ce0f3803f030803d03f40f100c303033c43c2
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 23757239217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f4cfdc3c403d00c3c3003c703d
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3300ff03f033b0ce0f0b3c23f08cce
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 23059639217
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fc0fd00c033003c43c2
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 23066039217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03f403003c4302
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 23133239217
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c0ce0f38c3f0ff43f103f43f000c00f003c43c2
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 23453239217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc3c200c00f103f40ce
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 23773239217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33303383ce30fc0fd0ff4ff000c0cf003c43c2
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 24093239217
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3ce0cccf3f0f080fd0ff40f100c00f00fc40ce
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 23075639237
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f133c4c0c00c3030c030ccc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3fecff80fe0f0b3c23f0b0fe
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 23075639337
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80f100c000c30300fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 23075639377
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0803e03f80f100c0c3030300fd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 23075639437
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f83c203fbcfe33f40f103f4c3c00c3c30f0f3cfd
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 23075639457
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30fc3c203f8cfef0c40f100c0c3cf0f00fd
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 23075639537
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0fe03f43fd0f083fe
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 23075639557
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403030f00fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 23075639577
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403030f00fd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 23075639597
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30fc0fd00c0c3c03c43c2
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 23142839217
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd33c7cf100c303003c4c3d
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc0330fc3fe03f8cfef3f8ffe
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 23782839217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f33f83c203fbcfe33f7c3d03f40f100c3c3030f7cfd
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23146039217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2f0080fdc3f4cc2f3c70f133c703100c303003c703d
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f3ff83fecffbffe33f80fec3f8c3e3f0bfc2f0fbcfe
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 23786039217
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcfdc3f4cfdf00b0f1c0f703100c3c3003c40fd
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe30cfc3e03fbfc2cf08fc230fb0fe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 23085239217
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03f403003c43c2
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 23091639217
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f83fe30fc0fd0ff40f100c03f00fc43c2
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 23094839217
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f03f43fd00c00f10fc43c2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 23098039217
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03f403003c43c2
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 23485239217
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0ff83c33cfc3fd0f080f100c033003f40fe
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 24125239217
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f303f83fe30fc0fd0ff40f100c03f00fc43c2
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 24384439237
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f083c330fc0f100c000c03300fd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 24384439297
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff030c3c300fc0fd0f080cc00c000c03c4003
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 24384439337
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c40fd00c033003303c2
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 24384439377
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f083c330fc0fd00c00cc03c4302
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 24384439397
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc40cc00c00f00fc03cc
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0f083030f0c0ff
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 24384439437
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40fd0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c2f3f43fd0f0c0ff
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 24384439497
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c43c2
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 24384439537
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff03f40f10fc40fc00c03f00ff03fd
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 24384439557
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43f103f43fc00c00fc03c43c2
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 24384439577
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c43c2
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 24384439597
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c43c2
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 24531639217
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03f43c200c033003c40ce
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 24563639217
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080fd0ff40f100c03f00fc40fe
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 24704439217
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30fcf3f33fc3fd0f080f100c033003f43c3
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 24832439217
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3fd0c083f100c00f103f43c2
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 25024439237
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f7ccc00c300c33300f1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffccc3f03ff3f33f0bfc20fccff3
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 25024439337
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f330fcf3f03c40fd00c030c33303c2
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 25024439457
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdfff40fd33f7cfd3ff00f100c3c3033f3c3d
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 25024439537
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f0f083f303fc0fd03c43f10ff00300fc0cfc3ff03fd
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 25088439217
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff43c233f403003c40fd0ff4c3f
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 25344439217
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc0fd0ff40f100c03f00fc43c2
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 25472439217
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff0ff43c200c00f103f43f3
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 77279277
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e000c0fd00c00cc03c43c2
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 99679277
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c200f80f100c0c3003300fd
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 3904479297
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c00f000c0c20f080c303f40f100f40cc00c000c00c4002
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14144479297
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c20f0c0f100c0c3003300fd
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 16704479297
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdc33303100c300c03300f1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c3cf0cfc33f0800333083c2cf08cc3
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 5184479437
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30f08003003c0f103f4c3c00c3c3003f0cfd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 7744479437
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf0f08ffdfff43c3f3f40fd33f7ffc0ff0ffc03c43fd
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 9024479437
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3cf7f3d03c403d0cf40fd
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0f0c0cf03083c2030cccf
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 11584479437
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fff43c2000c3fd03f4cfdf3f4ffd
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3c30f003cc0ff03cf0f
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 20544479437
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcffff3f43fd0fc40fd33f43c2
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21824479437
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3c20f0c3ff0ff4ffd03f4cfdf3f7ffd
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 5184479457
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f30f40fd00c00fc03c43c2
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 7744479457
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fd0f083c303c4c3d00c033003f0f3d
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 10304479457
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c20f0cc3d00c00fc03c40fd
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 11584479457
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc40fc00c00f00fc03fc
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3c233f43fd3ff4303
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 15424479457
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20f0cc3d00c00fc03c40fd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 20544479457
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3ff4cfd0ff43c230f40f10fc40fc00c03f00ff00fd
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 21824479457
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f083fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 23104479457
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20f0cc3d00c00fc03c40fd
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 24384479457
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20f0cc3d00c00fc03c40fd
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 77279477
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3303b3c23f0b003c3f70f103f70fc00c00fc03c43c2
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 86879477
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c403dc0f70fcc0c703c00c003c03f00f1
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c33f08c0e33083c2cf080c3
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 118879477
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 5184479497
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcf0cfc3c00f3c23f083c3c3f70f103f70fc00c00fc03c43c2
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 11584479497
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000c3c3003c0fd00c00fc03c43c2
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 14144479497
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f0f083c3f0fccfd03c40fd33f0030f0c00fcf3f3cfd
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 20544479497
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 21824479497
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 24384479497
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c43c2
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 195679297
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303383c20038003000803d03f403100c000c03c40c2
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 195679437
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203380f100c0c3000f00fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 195679457
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203380f100c003c30c40fd
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 195679497
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f700203c70f100c003c00c403d
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c3033b0cecf08fc20038c03
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1485279217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03383c303f403003c43c2
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 14285279217
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0c0fd00c0c3003c43c2
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 227679237
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f133c40fd3030ccc00c3030c0300f1
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fecf08fc203f83fe
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 227679257
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b03d03f70fdc0c40f100c0c3030330f1
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0fecf08fc2c0fb0fe
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 227679277
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030803d03f70fd00c40f100c0c3030330f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c300f80fe0f0b3c23f0b0fe
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 227679297
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c203f70fd00080f1c3c4c0c00c0c3000c403d
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c303fb0fecf08fc200fb003
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 227679457
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0f0c3c203f8cfef0c40f100c0c3cf0f00fd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 227679477
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc203f70fdf0080f1c3c4c3c00c0c30c0c703d
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f30c3c3cf0c0fec3fbfc2cf08fc2c0f8cc3
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 227679497
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20f0b00203f70fd03080f1c3c4c3c00c0c3000c403d
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c30c3c3cf0f0fef00c03e3f0bfc203f80c3
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 1536479277
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c303083c20f0c03d03f403100c000c03c4002
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 1536479437
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20f0c0f100c0c3000f00fd
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1536479477
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080fdc3f4c0203c70f100c003cc0c703d
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f0f00f033c3c3cf08fc2330f3c3
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 1536479497
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0fd0f0b0f100c003c03c40fd
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cfc3033c3c3000f003300f3c3
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 4099679217
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00383c303f403003c43c2
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 4131679217
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c0fd00c0c3003c43c2
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 14336479277
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030803d03f70fd00c40f100c0c3030330f1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c33f0c03f030f0c30f0b3c23f083c3
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 14336479477
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc203f70fdf0080f1c3c4c3c00c0c30c0c703d
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0ffc3c0ffcc30f0ffc2cf08fc2330f3c3
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 15616479217
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c330f403003c40fd
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 704479237
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcffc2cf08fc20fcf0fdc3c40fdf330030c030ccc03c43c2
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 717279277
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc0333f0bfc2c0383f3
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 723679277
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c2c0380f100c0c3033300fd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 726879277
noncomputable def c1636tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c730310f3333cccc00c7330c0c3333c0c000c3300c0cc3330cc
noncomputable def c1636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30f4033dc03c70cf1c00f43331cccc403310f0c73c31c0cc400f1
noncomputable def c1636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c1636tll c1636tlr
noncomputable def c1636trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf08c3c2303080cc233308c002330080cfd003f700fdc33f4c302
noncomputable def c1636trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330fccc0f3033ccccf3303380cce33038c30e00338ccce
noncomputable def c1636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1636trl c1636trr
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1636t⟩
theorem c1636tll_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tll.values = true := by
  decide +kernel
theorem c1636tlr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tlr.values = true := by
  decide +kernel
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c1636tll c1636tlr (by decide +kernel) c1636tll_closed c1636tlr_closed
theorem c1636trl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trl.values = true := by
  decide +kernel
theorem c1636trr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trr.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1636trl c1636trr (by decide +kernel) c1636trl_closed c1636trr_closed
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 739679277
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03ecf08fc2ff083f3
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 755679277
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0ff43c2c3f8fcc03c4ff000c0cf033300fd
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 758879277
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ffb3fec0f83fd0f0b0fe3fc4cf10fc4fcc00c0ccc03c40fd
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 1984479297
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f33f0bfc2cfcc3c203f70fd03c40303333cccc3c73c2
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 4544479297
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x203080fdc3c403dc3f7ccc00c4c0c00c0c3033300f1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcf00f0fcf3f33fcf03303ccfc20f0b3c2ff0b0f3
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 8384479297
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3c20fcc0f100c0c3033300fd
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 10944479297
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080fdc3c703dc3f7cccc0c7c0c00c0c3033300f1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3f3cc3f33fcffc2c0cf3c2f3083c23f08cf3
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 17344479297
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0233080fdc3c703dc3f7cccc0c7c0c00c0c3033300f1
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcf03f0fcf3f33fcf03333ccfc20f0b3c2ff0bcf3
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 21184479297
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30ff43c2c0fcfcc03c4ff000c0cf033300fd
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 23744479297
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2c0f40fdc3f7ccc03c7c0c00c0c3033330f1
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3c0fc3f3cfccff3c0cccf3cf08fc2ff0bcf3
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 8384479437
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43c20f3fcfd0ff40fdfff00f133f4ffd
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 9664479437
noncomputable def c1648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40f100f7ffc33f3cfc3ff0331
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1648tll c1648tlr
noncomputable def c1648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308ffdfff7cfdfcf40fd33f43fd
noncomputable def c1648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tll.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tlr.values = true := by
  decide +kernel
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trl.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648trr.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 21184479437
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc3fd03f4cfdf3f43c2
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 22464479437
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43c2
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 5824479457
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33f0bfc200ccff3
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 12224479457
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c03303f43c20fcc0f1f0f4f3000c0c3033f3f3d
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 16064479457
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3c20fcfc3d00c0cfc03c40fd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 18624479457
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f40f100c3c3033f3c3d
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 21184479457
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f1f0f43fc00c03f033f0ffc
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0fffffdf3f43fd3ff43c2
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 22464479457
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c20ff7ffd0fcfc3d03f4ffc00c0cfc03c7cfd
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 25024479457
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd0f08cfff3f7c3d03f4ffc00c0cfc03c43fd
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 717279477
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0333f0bfc2f0383f3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 8384479497
noncomputable def c1659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c1659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f4ffcfcf0cfcf3f3ffc
noncomputable def c1659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1659tll c1659tlr
noncomputable def c1659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cc3c20ff4ffdfff7c33
noncomputable def c1659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0f3fcfff3f03fccf
noncomputable def c1659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1659trl c1659trr
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tll_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tll.values = true := by
  decide +kernel
theorem c1659tlr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tlr.values = true := by
  decide +kernel
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1659tll c1659tlr (by decide +kernel) c1659tll_closed c1659tlr_closed
theorem c1659trl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trl.values = true := by
  decide +kernel
theorem c1659trr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trr.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1659trl c1659trr (by decide +kernel) c1659trl_closed c1659trr_closed
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 9664479497
noncomputable def c1660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d03c403d3ff3ffc0cc4c3d
noncomputable def c1660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1660tll c1660tlr
noncomputable def c1660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3c2f0cff333ff7ffd33f7cfd0ff40c2
noncomputable def c1660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cf0fcfff3f03cccf
noncomputable def c1660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1660trl c1660trr
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660tll_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tll.values = true := by
  decide +kernel
theorem c1660tlr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tlr.values = true := by
  decide +kernel
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1660tll c1660tlr (by decide +kernel) c1660tll_closed c1660tlr_closed
theorem c1660trl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trl.values = true := by
  decide +kernel
theorem c1660trr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trr.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1660trl c1660trr (by decide +kernel) c1660trl_closed c1660trr_closed
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 21184479497
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0f083f303c403033f00fd
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 22464479497
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff0fccffd0f0bc3f33f43f103f4ffc00c0cfc03c43fd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 2048479297
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f083f3003c0fd00c00cc03c4cfd
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 14848479237
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0f080fdc3f4cfdf3300f100c300c33330f1
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff33f0bfc20fcfff3
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 14848479297
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0f080fdc3f4cfdf3300f100c0c3033330f1
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffcfccff33f0bfc20fcfff3
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 14848479497
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc3c20fcc3ff33f40f103f4cfc00c3c30f3f3cfd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 835679337
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c233380f100c0c30c0300fd
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 835679437
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080fdc3f40f100c0c30c0f30f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce3f0bfc233383f3
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 835679457
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c230c40f100c003cc0f30f1
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccceff080cec33bcce
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 835679537
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3c203f43fd333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 2125279217
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f3333bccecfccfc20f0b3c203f403003c70f1c3f7fc2
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 8525279217
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc0fd00c0c3003c43c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 14925279217
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0fd0f0b0f100c0c3003c40fd
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3ff08ccef33b3f3
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 21325279217
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f33338fcec0fc0fd0ff4ff000c0cf003c43c2
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 867679237
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0f0bcf1c3c4cf103f4cccf33300c00c3030f0300f1
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff83f3cfcc3fecff8cfe3f0bfc2f3f8ffe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 867679337
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f43c233fbc0c00c000c30300f1
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 867679457
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f08cfef3f80f100c3c3cf0c40fd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 867679537
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ff83fd0fc40fd0f0bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 867679577
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f08cfe03c4030f0f00fd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 2176479237
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3ff083f33fcf3c2c3f43c2c3c4030c0300f103f4fc2
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 2176479297
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3f43c2cf0b0f100c300c03c40fd
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f300ccc33f0cf3f3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 2176479337
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3c20fcc0f100c0c30c0300fd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 2176479397
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cfc330fcc0fd00c300c03c43c2
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 2176479437
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080fdc3f40f100c0c30c0f30f1
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f33f0bfc20fccff3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 2176479497
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3f43c2cf0b0f100c303c03c40fd
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f330cfc330fccff3
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 2176479537
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3c203f43fd0fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 4739679217
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c0383f33fccfc20f0b3c203f403003c70f1c3f7fc2
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 4755679217
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e0fcc0fd00c0c3003c43c2
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 4771679217
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0fd0f0b0f100c0c3003c40fd
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f3ff0b03e0fccff3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 4787679217
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0fcc0fd0ff4ff000c0cf003c43c2
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 8576479397
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd0f08033f03030c00c000c30300f1
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303fc0ffc3c3f33ccff33f3cc00f
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 14976479337
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f43c20fcfc0c00c000c30300f1
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 14976479537
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fd0fc40fd0f0bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 16256479217
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0f083f3f0f403003c40fd
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 21376479397
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083f103f43fd0f30fcc00c00f033300f1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f33cc3f33fcff3f
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 21376479437
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0ff43c203f4cfdf3f43f3
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part186
