import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1552M : Machine 4 := unpackMachine4 8939845377
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfbcf2ffc8f3230cbc32fcc80f13c33f0cf0300300cc0c0c0c30032
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fc0ffc3cccff3ccf33fcccc33f0f8f3ef0cfff3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 8939845397
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8f3ef3cbc32fccbff2fc3030c3c30c0c00c000cf0300f1
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccf003c3f3ffcc0f3f0cff33f3ccc0f
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 8939845457
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3ef0c8c3ef0cc0f133c4f3c00c033cfcf3cf1
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 8939845477
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30f8cf2f3cbc3303c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 8939845497
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf3203c7c32f3c833c3cf0c3c00c0330f0f3f3c
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 8939845537
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c00f00fc3c3c
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20fc7c32fccbffcf3f03fc3ff00f1
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 8939845577
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2fcc80f2ffc80f13cf3f3cf0f003000f0c3c0cf3c32
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcff33f3cfcfe03f8cfef0ccc0f
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 8939845597
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf3203c7c32f3c833c3cf0c3c00c0330f0f3f3c
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffc3c0cff33c3f3ffcc0f3f0cff33f3cfc0f
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 15339845337
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0cccfff0300f100c000c3033c32
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 15339845537
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3333ffcfe30fbc3e33f8ffe
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 21739845237
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c80f1c3c4c3e3f303cccf300cc00c000cc333fcc
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 21739845277
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3f8c3e03fbc33c3c7fcc03c73cc00c03cc3f33c32
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 21739845337
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32ff300f10f30cccf330fcc3c33c0c0c3000c00c03303033f0c
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fcccc3ef3cbff23cfbff3
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21739845377
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc8cf2f0c8332f3c80f13f33fccf3300300fc0ccc0f303f1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccf33fcccfffffbcfe3ffbf3e0cf8f3e33fbc33
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 21739845397
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fccff30ccc00c00f00333ccc
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2f0cbf32f3c8c3e
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cfc33f3f8ffefff8333
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 21739845477
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfef0cc0f1f0c8ffc00c03fcfff0c3e
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 21739845497
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0cccfffff00f100c03fc3ff3c32
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 21739845537
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4ffc00c03f00ff3ffc
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef0f8cfef3fbffe
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 21739845577
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c03fc3ff00f1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccfff3ffffef3f83fe3ffbc33
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 21739845597
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f1f0c8c3e3ff3ffc00c03f00ff00f1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f3f3f8ffefff8cff
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 236197257
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f8cfef3fbc32ffc700d00c8c3e
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 428197257
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e000fc32f3c700d30f80f1c3c4ccc00c3030f330cf1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1068197257
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfef3f8c3effc700df0cbc3e
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 428237257
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc32c034c3230f803103c40cc00c000c333000d
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 492237257
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0330cbc3230f80f10034ccc00c00cc00c700d
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 556237257
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c43f10034ccc00c00f00333ccc
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333f8003300cc3e30cbc3200fbc3e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1068237257
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfc3ef0c8c3e33f800d03c43f1333003003c00ccf33300d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1132237257
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330cccc3efccbcf23cfb0cdcc340cd03c40303330fccc037c32
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1196237257
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3e03fb00d00c0ccc03c7c32
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 428317257
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3230f80f100c030c333303d
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 492317257
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd0cf733d03f433103c43cc00c0ccc3f3303d
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc33cf80c3330cff2ffc8cf2f0cbf32f3c8c3e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 556317257
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83fdccf40fdc3f73fd
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3c8ff2ffcbc3e
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3c33f0ccc3f3f8ffefffbcc3
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 1068317257
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff703d03c43f103f43cc3f30ccc00c03f0f333fcc
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcfcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 1196317257
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf30ff8cfef3f8ffe30fb03df0cbccc00c0ccc03c7c3e
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 3884165297
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3f8c3effc4032f0cbc3e
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 5356165297
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33fbcfe000cc3effc4032f0cbc3e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 5548165297
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03cc3ef3c7c32f0f80f1c3c4ccc00c3030f330cf1
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 6188165297
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcfe00cfc3effc7c3230f8cfe
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 7724213297
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3cc3efccbcf23cf80cd3f300f13cc003030c03303333c32
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 10284165297
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f33f800f30f8c32f0cbc3e0fc7ccc03c40cc00c00f03330032
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 11948165297
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f8003300c0f100c000c3333c32
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 12076165297
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c43f100c8ccc00c00f00333ccc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f300fc03003ccfe00f8c3ef0f8003
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 12588165297
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc33003c033f0f8cfe30cfc3203c43f1333003003c00ccf330c3e
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 12716165297
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fe30cfc3200c0ccc03c4c3e
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 14124229297
noncomputable def c1596tlll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x2011c9c6854490003231626144000c8c5800059a3f120900002793c301400050007120900000f484683c00001c1f0c0500000d8640c000000941903000d02c00000c000000000003000b82c00000c0012110000030000001c07c3014
noncomputable def c1596tllr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0xc16685b60994668d0323a55c0c1665db60994093016439859068b629ad28f4408569a16d56014cdf64e716c05098a6b3d300c164000cd0a4001aa86f382d014259514c094867700032e2301424a514c0940509656130250001559ed00cc
noncomputable def c1596tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 53515293336688) c1596tlll c1596tllr
noncomputable def c1596tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x2aa8de54de6980c73a16d659e20a4571a59a84124d7f976d9a1660a9a26aa448291747f6697031ce5db596789c5f5c69a1862717c8e9619f43059747f978219a3695e54dd00c2ba16d657019a354de54dd05f86163b547712a3c0c8e9628
noncomputable def c1596tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0xce71a685597d309803238a51424c1fe5e6965865403235c49400300ca4d8ad000c6d65362b4144a5db5c13559340003160b40015acf45025772e0003160b40000640c1401386323a57da800000000c140100004727050041448000c7045
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 750470617753240) c1596tlrl c1596tlrr
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 53525454624192) c1596tll c1596tlr
noncomputable def c1596trll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x19650643200002936190c8000194d86432000594190903800140000240e00053619090380000f4503c1682aaa57974a34b5288e96a23d82aa537974a364599e54e9a35000c6d6594734150285b67a15916623a5a68d4142400001c02
noncomputable def c1596trlr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x68b696a1bd2a00056d9e4f40814cdf6016d1e09256d6545368c1640c590cd209250329453680069f6011ce2867703163b2e814259650946600058047332781424a4d8946600056d701f128003dacf48452050965362519814265e68fcc2
noncomputable def c1596trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 86108044362) c1596trll c1596trlr
noncomputable def c1596trrl : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x144a5e6934ff001a6b3d2d21e19500c5924ef000c031c2b1fd64d000002c0f051200001107c0031b5c0ac7f598279747faa824c08e29ae620533a1567b9c8cd6e95f64e02829153a68966a0a46969a259a09256d6561949dcb800002c0f
noncomputable def c1596trrr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 15 0x17e180c8dde9782aaa5a6a389cce7295f57e4f916679748d7fc68e296a18dbf0540a156857be0aa94e9a8e2759827f97916de45988d7235a72d4a238a8f6bc0031b679cd3f093003295945c24c1b595651709306d655961d6609a68645b7
noncomputable def c1596trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 213717779825935) c1596trrl c1596trrr
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 420118894060882) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 115322387825037) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 37 2 8 0xa5a8a5a653a623a569a16d9e979a7f976594238a7d80747fa57da579537979746d70a16d976d8a6b5c696d65235ca156795380476b3d6536293603290323031c94193619031600030000), (unpackWindows 25 2 8 0x82aa339c309882915f865982867791669c5f305986542d4a05401a38593405330930772e1a2d001a0512000c050900050000), c1596t⟩
theorem c1596tlll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlll.values = true := by
  decide +kernel
theorem c1596tllr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tllr.values = true := by
  decide +kernel
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 53515293336688) c1596tlll c1596tllr (by decide +kernel) c1596tlll_closed c1596tllr_closed
theorem c1596tlrl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlrl.values = true := by
  decide +kernel
theorem c1596tlrr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlrr.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 750470617753240) c1596tlrl c1596tlrr (by decide +kernel) c1596tlrl_closed c1596tlrr_closed
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 53525454624192) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trll.values = true := by
  decide +kernel
theorem c1596trlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trlr.values = true := by
  decide +kernel
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 86108044362) c1596trll c1596trlr (by decide +kernel) c1596trll_closed c1596trlr_closed
theorem c1596trrl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trrl.values = true := by
  decide +kernel
theorem c1596trrr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trrr.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 213717779825935) c1596trrl c1596trrr (by decide +kernel) c1596trrl_closed c1596trrr_closed
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 420118894060882) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 115322387825037) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 14124301297
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ccc00c0c3033300f1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8c3e03f70fdf0cbc3e
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 14124309297
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00ffcf0320cfc8303e03f3000f1000c330300c330c0fd
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 18348165297
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc003300cc3ef3c7c32f0fb0f1f3300f1c030030c0c000c3330cf1
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 20524173297
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13333cccc3c7cf003330f000c00f033c30cc
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03ff0f8cfef3fbfcdf0cb3cdffc43cd3f34c3e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 20524213297
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f300f10f34ff000c033033c0ccc
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcf3ef3cbff230fb03f
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 20524253297
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3230f80f100c0cf033303fd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 23084165297
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3203c43f133c83cc3f30ccc00c03f0f333fcc
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ffcfe3ffbc3effc8c3e33fbffe
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 24748165297
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf23330fcc00c03300c300f1
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3c33cf80c3330cfc3
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 24876165297
noncomputable def c1605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c1605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf20ccbf3233c8ff2
noncomputable def c1605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1605tll c1605tlr
noncomputable def c1605trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fffe330fcfe3cfbf3e33f8ffe
noncomputable def c1605trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f3f0ffc3c0fc0ff
noncomputable def c1605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1605trl c1605trr
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605tll_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tll.values = true := by
  decide +kernel
theorem c1605tlr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tlr.values = true := by
  decide +kernel
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1605tll c1605tlr (by decide +kernel) c1605tll_closed c1605tlr_closed
theorem c1605trl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605trl.values = true := by
  decide +kernel
theorem c1605trr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605trr.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1605trl c1605trr (by decide +kernel) c1605trl_closed c1605trr_closed
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 25388165297
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33fbc3203c43f130f83cc3f30ccc00c03f0f333fcc
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3f33fcccf33ffbffef3cfff3
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 25516165297
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf33ffbcfe0ffbffef0fbc3230fbccc00c0ccc03c4cfe
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 44165337
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cfbf32f3cbff23f300f100c030c3333c32
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 172197357
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1000c4033103cc403cc000c000cc0c3300fcc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ffc8303e0000c30f200c3430323c0c833f2
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 236197357
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f30ccc00c00ccc333ccc
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0c3730d3c340f1ccc4f31fcc70f1
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe00f8c3ef0f8ff2f0c8cf2f3cbff2
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0fffef3f83fe3ff80c3
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 428197357
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330fbcf2ffc8f3ef0c80f10c34ccc00c03303f33f32
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 556197357
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbc320cc8f0d03c43f10c37f0d
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1612tll c1612tlr
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0fffef3f8ffe030ff3ef0f8f3effc8cf2f3c8ff230f8cfe
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 620197357
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c33cfbff230f8003fcc830df0c8fcc00c0ccc03c7cf2
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 812197357
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f3cc37c3230fb0f13034c3100c0ccc03c430d
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1196197357
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc37c320c340f10fc4f0dff303cc3f30ccc00c03f0f330331
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f33ffbffec3cfc3e33fbff20fc8ff230fbcfe
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1260197357
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e03cc30d00c0ccc03c7c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 108237357
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000fff2fccbcf230f80f10c34ccc00c03303f33c32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 172237357
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833103c430d0f30fcc00c00cc3330031
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc8c3e3cfbcf23ccbf3233c8ff2
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 428237357
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8003f3cbff230f830df0c8fcc00c0ccc03c7f32
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 492237357
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833103c430d0f30fcc00c00cc3330031
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc8c3e3cfbcf23ccbf3233c8ff2
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 620237357
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8003f3cbff230f830df0c8fcc00c0ccc03c7f32
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 748237357
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d3330fcc03c4cf000c0c303cc0ff0
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f8f3e00cfcf20f37c32fccbff2
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 812237357
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf8033ffcbf32f3c8c3e0c34f3103c4fcc00c0ccc30c7c32
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 876237357
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cc40f10c343cc00c00cc3330fcc
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc8c3e3cfbcf23ccbf3233c8ff2
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 1132237357
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8033f3cbff230f830df0c8fcc00c0ccc03c7f32
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1260237357
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cfbff230f8033fcc830df0c8fcc00c0ccc03c7cf2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 236277357
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f30ccc00c00ccc333ccc
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf40f1ccc4f31fcc70f1
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f8c3ef0f8ff2f0c8cf2f3cbff2
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0fffef3fb3fe3ff8cc3
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 812277357
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbf3df0cbc330cf40f1f0f7ccc00c0cccf0c4f3d
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 108317357
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10cf4fcc00c43310330ccc00c000c0c303cc
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fff230f8f3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 172317357
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030fff2fccbcf230f803d0cf4fcc00c0ccc03c7c32
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 236317357
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10cf4c320f30fcc00c00cc3330331
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3e0cf8f3e3fcbff2fcc8cf2f3c803e
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 428317357
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030fff2fccbcf230f80f10cf4ccc00c03303f33c32
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 492317357
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3e3cf8ff233cbcf2ffcbc3203c433d3f3003033303cc0cc7f32
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 620317357
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33cfbff230f8003fcc833df0c8fcc00c0ccc03c7cf2
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 748317357
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3ef3cbc32fccbff200f4fcc03c4f0c00c0c0c333033d
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 876317357
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f3f3cbff230f833df0c8fcc00c0ccc03c7f32
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1260317357
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc3ef3cbff23cf833df0c8fcc00c0ccc03c7f32
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 44165377
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf3203c43f1f0c83cc3f30ccc00c00f0f333fcc
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffefcf8cfef3fbc3e0cfbff2f3c8ff230f8f3e
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1324165397
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0c8c3ef0fbcfe
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 2604165397
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f830f03c40303333c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 3884189397
noncomputable def c1641tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c4ff000c03f0cfc3ff0
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff343cdcfc4ff1ffc73cd
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1641tll c1641tlr
noncomputable def c1641trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ec3c83f2cfcbc3e
noncomputable def c1641trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fffe0ffb3fe3ff830f
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1641t⟩
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tll.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tlr.values = true := by
  decide +kernel
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trl.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trr.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 3884197397
noncomputable def c1642tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33000f1cc333f3f00c330f0ccccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff373fcd33f340fcdc3f37cfcd3ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1642tll c1642tlr
noncomputable def c1642trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f833fec03fbf03e003f8f0fef03cb00f2303cbf032fff34f032003c8303e
noncomputable def c1642trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3cf30ffcc3f03cf0cc3cc30ff0c3c030f3cffbf3fec0c3f330f
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1642t⟩
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  decide +kernel
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  decide +kernel
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 3884237397
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d792814c52fcbf36000000032814c52bcbf36131480ebcd80152bcbf360054bf2fcd88a62001e5100003f2fcb02a62001e51000000ebcb00000000060000280079240000bcbf2c005480ebcd8
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c52001e2b80549d798be8a620002278002800048e2a62000227805480078ae01520000e08a98e5f9a258a6397e68962989d79a25000a75e6894a989d79a25000b97e68953188000382
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106926721) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a6203ad39a29880eb4e68a6d97e5f4800665f97d22a6d97e5f4800280eb4e62a6c75e5f4a29b00075ca001875e5f4800600075ca015397e62f9314e5f98be2a6c001d72a29b1d797d2
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152fcd2d1d314bf34b470152bcd2d1c05480f2b474c5203cad1d314af34b470000bcd185e298bf2f4e6000003c985c002bf2f4e62a62bcbd39a298af2f4e62a62fcbd3980003f34617
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720565478) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311203891390) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197e4ebcbf2f5e5e03ac0038000), (unpackWindows 6 3 5 0x229895314c5202a40028000), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106926721) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720565478) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311203891390) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 3884253397
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43f1ff300f10ff4cccf330ff000c03f0ffc0fcc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffef3f8ffe0c3cc3ef0f83f203cb0f2cfc8cfe
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 3884261397
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f43f1f0f7cfdf0c4cccf330ff000c03f0ffc00f1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ffffbcfe3ff830ff0fb3f230fb0f2f0c80f20fc8cfe
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 3884269397
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c320fc43fd3ff4cccf330ff000c03f0ffc00f1
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3fc3e33fb3f2c3c83f230fbcfe
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 3884277397
noncomputable def c1647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc003c730ccfcfc030cc3c33033f0ccfc0c3f0000c003f0f0fc0f3f0
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff4f0320fff73ffd3fff40ffd33ff4fff10ffc73ff1fffc7cffd
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1647tll c1647tlr
noncomputable def c1647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f833fe303fbc0fe3c3f8303ecc0f8c0f2003cb00f2f03cbf03e
noncomputable def c1647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffcc3c33cfccf3c330fccc3cc30ffcff8030ff0c3cf30f
noncomputable def c1647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1647trl c1647trr
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1647t⟩
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  decide +kernel
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647trl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trl.values = true := by
  decide +kernel
theorem c1647trr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647trr.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1647trl c1647trr (by decide +kernel) c1647trl_closed c1647trr_closed
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 3884301397
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c320fc43fd3ff4cccf330ff000c03f0ffc00f1
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3fc3e33fb3f2c3c83f230fbcfe
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 3884309397
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8ffd0fc43fdfff4cccf330ff000c03f0ffc00f1
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ccfef3f8c3e0fcb3f2f0f83fe
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 3884317397
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75e4a058f480ebcd8b3d203af36000000032812a62001e511e988007944000000006000028007924000003af2c005480ebcd8
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63d2001e2b8a98800089e7a62000227805480078ae01520000e093188000382031e75e6a959679d79aa5b59e75e6a94002800048e
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701995685) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x659e03ad39ad6b1d797d6000a03ad3980c780eb4e6001875e5f580cb1d797d60018001d728a9b00075ca7a6c001d72996b1d797d6
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cf480f2b47b5acbcd6cfc05480f2b4763d203cad1c0cb2f35b3f000003c985c0002f356170018bcd6cfd96b2f35b3f
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120160486630) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089289476270) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3af203ac0038000), (unpackWindows 14 3 5 0x2d6b32d6032cf4c4a98dacf659e063c00659e963d202a40028000), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701995685) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120160486630) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089289476270) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 5356165397
noncomputable def c1651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4f0cc0c33330ccfc333c3f00033303f0000c003f030fc300cc
noncomputable def c1651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f20c0c8f032fc0cb3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c1651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1651tll c1651tlr
noncomputable def c1651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3033cffbf3fe00c0ff0fe0cffbf03ec00f8303e3c3fb33fe
noncomputable def c1651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ff0c3c330fccc3c030fc0c3cc0c30030f00c3f030cc30f
noncomputable def c1651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c1651trl c1651trr
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1651t⟩
theorem c1651tll_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tll.values = true := by
  decide +kernel
theorem c1651tlr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tlr.values = true := by
  decide +kernel
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1651tll c1651tlr (by decide +kernel) c1651tll_closed c1651tlr_closed
theorem c1651trl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trl.values = true := by
  decide +kernel
theorem c1651trr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trr.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c1651trl c1651trr (by decide +kernel) c1651trl_closed c1651trr_closed
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 5548165397
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3cfbff230f80c3fcc80f1f0c8ccc00c03303f33cf2
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 5612165397
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc833103c4c320f30fcc00c00cc3330031
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c303030c3c3ffc8c3e33cbcf23fc8f3e
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 5676165397
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3c833200cbc323cc80f13f33fcc333003003c00ccf3303f1
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0f0c0c3c30f3c3fffbcfe3ffbf3ef0f8f3e33f8303
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 6252165397
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ff1ffc40f100c0cccf3303f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0f3f0f8cfef3fb0f3
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 6316165397
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc83f23fc80f2f0cbf32f3c80f13f33fccf3300300fc0ccc0f303f1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0fcc0f3c3cf3f3fffbcfe3ffbf3ef0f8f3e33f8333
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 7724165397
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0c3fcf2ffc8c3e03c7c3200c0ccc3f33f32
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 9132165397
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f1033c4f0320cf303fcc000c030cc033300c31
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3e00c0c030f3ffc8303e3c3c8fcf23cfc8333e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
