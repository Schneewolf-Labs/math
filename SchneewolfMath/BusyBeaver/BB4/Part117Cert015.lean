import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1745M : Machine 4 := unpackMachine4 483969477
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc30f3c3c33f33f03fc3c3000c0c300fc3ff0
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c004c013ff3ffc0007c01
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008ffdfff4002f3f43fd03f70fd33f73fd
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 547969477
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00c3fe33fbcfe3ff803ef0f8c0233f7cfdf0080fe
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 739969477
noncomputable def c1747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07ffc0ff33fc3ff00c1
noncomputable def c1747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1747tll c1747tlr
noncomputable def c1747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7c02f3f43fd03f70fd33f73fd
noncomputable def c1747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1747trl c1747trr
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1747t⟩
theorem c1747tll_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tll.values = true := by
  decide +kernel
theorem c1747tlr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tlr.values = true := by
  decide +kernel
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1747tll c1747tlr (by decide +kernel) c1747tll_closed c1747tlr_closed
theorem c1747trl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747trl.values = true := by
  decide +kernel
theorem c1747trr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747trr.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1747trl c1747trr (by decide +kernel) c1747trl_closed c1747trr_closed
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 803969477
noncomputable def c1748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc130040c1cff0ffcfff30c1
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1748tll c1748tlr
noncomputable def c1748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffdc00bc020ff73fdc3f4cfdf3f4ffd
noncomputable def c1748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff8033f3f83fe03fb0fe33fb3fe
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tll.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tlr.values = true := by
  decide +kernel
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748trl.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748trr.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 867969477
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffd300bc020ff73fdc3f4cfdf3f4ffd
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 931969477
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbffdf00803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfffec0ccc330ffb3fec3f8cfef3f8ffe
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 1059969477
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c10ff0cfcf3f0ffc30f3cf00fc3c3000c0c3033c3c3c
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffef3f80fe33f83fe00fbffdf0083fd33f7cfd3ff7c3e
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 1123969477
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f07cc10f073c103070c1cff0ffcfff0cc1
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7c02f3f43fd03f70fd33f73fd
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 8996769477
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf40c10f04ffcf3f03fcfff00fc30f3c3c03c003030c3c300fc0cfc
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffe303c3fe33fbcfe3ffbc3e00f8c3ef3f7c3d03f4cfdf0080fe
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 10276769477
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf040fdfff03fc3ff00c133f0c3cf0f3c3000c0c300fc3cfc
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cffef3f83fefffbc3e03f803ef3f7c0230f8cfe
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 23076769477
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcffef3f83fefffbc3e03fbc0233f7cfd00f8cfe
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 101569477
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c33f0ff0ffc0c3cf0c03f000c303030c33f0
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1fff00c10ff33fc3ff30c1
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1756tll c1756tlr
noncomputable def c1756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3200fb3fd3ff7ffd33f7cfdff040fdc3f43fd
noncomputable def c1756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trl.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trr.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 165569477
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c1cff0ffcfff30c1
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffd00cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffefff8c03f3f83fe03fb0fe33fb3fe
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 229569477
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffdc0cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffefff8c03f3f83fe03fb0fe33fb3fe
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 293569477
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbffdf0c803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fffe000f0030ffb3fec3f8cfef3f8ffe
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 421569477
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc03f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 485569477
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d03043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc030ff8cfef3f8ffef0f803e30fbcfd03f4cfdf0c80fe
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 549569477
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00c3fe33fbcfe3ff8c3ef0fbc3233f7cfd00f80fe
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 741569477
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 805569477
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c1cff0ffcfff30c1
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffdc0cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33f3f83fe03fb0fe33fb3fe
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 869569477
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 933569477
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1061569477
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1125569477
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 1189569477
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f3f83fe3ffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 8998369477
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f0ff0f3c03f0ffc3f3003c3c3000c0c303cc0cf0
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d03043c10cf43fc3ff0cfcfcf00fcf3f3ffc
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ef3cbff200fbffdf0c83fd33f7cfd3ff7f32
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffff8ccff33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 10278369477
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f04ffc33f3cfc0ff3ffc
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e00fbc3e0cfbffdf3f43fd3ff7c32
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fe03f8cfef3f8ffe
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 23078369477
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3f83fefffbc3e03fbc3233f7cfd00f8cfe
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2595489497
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730fcf000400c1c0fc3c3f0000c0303000fc030fc
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03fec0ffbc3fec03f70002f3f04ffc1003f4003e
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 2595649497
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc100007c00100307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03c003e00ffb03fec03f40002f3f04ffc1003f70002
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 2595809497
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730fcf000400c1c0fc3c3f0000c0303000fc030fc
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03c003e00ffb03fec03f40002f3f04ffc1003f70002
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 2596289497
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc00ff0cc0c0f0f0000c3c0300c0c003f0
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d00304f0c103f043ffc0c3f033fc03ff3c001
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0008cffdf3ff43ffdf0ff433fd303f7c0fd30ff40ffd
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3cf00ff00f803fe03ff8f0cf
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 2596449497
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8f00f003f70002000fbc0010030403f0000c030300c3f00fc1
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 2596609497
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f03cfc00ff00c3c0f0f0000c030303c0c003f0
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f40fc1300f7c03d0fff3c00100ff033fc03ff000c1
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30002f0008cffdf3ff43ffdf0ff433fd0c3f403fd30ff40ffd
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf3ff3cf0cf0cf3cf3cf03ff8f00f000f8303e00ff830cf
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 2597089497
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730fcf000400c1c0fc3c3f0000c0303000fc030fc
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03fec0ffbc3fec03f70032f3f04ffc1003f4003e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 2597249497
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fc1c03040fc1cc007c0010c00400c10c3f0c3f0f0fc003f0000c03030c0fc330fc
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff8f00fc0ff8003e00ff8c3fec00c800fdc03f73fc1f3f043fc13ff04c032
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 2597409497
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc1f3f0700c1f000400c103f07c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f00f000f803fec0ff830323c0cb00fdfff0400fdc00cbf032
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 2598049497
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03040fc1f000400c1c0307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03f003e00ffb03fec03f70032f3f04ffc1003f4003e
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 2598209497
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f033fc3ffc00ff00ffc3fff03cfc003f00cfc0f0f0000c03030fc3c3f3f0
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd30ff400fd03f07c03d303f7fffcf00043ffcfcff00ffc3fff000c1
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1783tll c1783tlr
noncomputable def c1783trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc8003ef03cbfffdc00c8f3f20fff4cffdf3ff7f3fd0cff4f3fd03ff4fffd
noncomputable def c1783trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3ff3cf0cf3cf3cf0ff3cf00f3c33cfffe03ff83ffeffffbf0cf
noncomputable def c1783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1783trl c1783trr
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783trl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783trl.values = true := by
  decide +kernel
theorem c1783trr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783trr.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1783trl c1783trr (by decide +kernel) c1783trl_closed c1783trr_closed
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 3875489497
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03040fc1cc3f000c1c030703f0f0fc03030000c3003000fc030fc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03f003e00ffb03fec03f7c002f3f04ffc1003f4003e
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 3875649497
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc100007000100307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03c003e00ffb03fec03f40002f3f04ffc1003f7c002
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 3875809497
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0730fc0030700c1c0fc3c3f0000c0303000fc030fc
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fe3c03c003e00ffb03fe0000b00023ff0400fdc03f7c002
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 3876449497
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8f00f003f7c002000f8f0010030403f0000c030300c3f00fc1
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 3877089497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x320100003cbc806f2480038d4226201d76a24988075da80112000e390002576dba425e55db6e900448000180000000006022a38000180000001e5e42579576dba4
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12e3aee4def2b8ebb93795e401d53b8898800050f9262000143c002000048e000801e52faf248ebb6c50008000f2940448ebb6c54c540000e0897900754ee
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311307217565) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xebb00f201d40018000), (unpackWindows 11 3 5 0x1795c04bcaf225e524c4898a62abc9202240020000), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311307217565) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 3877249497
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3c03fc032003f4c032000fb30010030403f0000c030300c3f00fc1
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 3877409497
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff8f00ffc0cb30323c0c8003e003f400c103f0403f0000c030300c3f3c032
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 3878049497
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cbc8040020003ca5926201e5fa2f2480038e4226201e5fa0000000320195e597b6e9000265edba425e597b6e923aa8000180000000006000448000180000001e5e4004480038e4
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e3cbe4def2b8f2f9372262000143c97900794be95e401e52fa498800050f4c740002a7931500003820008000123af248f2f6c59262001f4a40448f2f6c54c74000f35400200794be
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590692252969) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cbc0018000), (unpackWindows 11 3 5 0x98eaf2b809795e44bca4989131bc9202240020000), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590692252969) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 3878209497
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdfc3f000c103f0430fc000c0303000fc0f0fc
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3cffbf3fe3c03c03fe3c3cbf0f2000f833fe
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 9251329497
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8000ee94044800a6c50000000c80400049af20100003bbc804002014daa40112054a2d00002a4d790000000006000448000180000001dde4004480038dc
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4a800a9372262002b12e38c00003032262000143d31c0000c2b318c0000c0f0630000303000800012380022a4d4be000801dd2fb1830000303
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 538257109) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b8152549a00280018000), (unpackWindows 9 3 5 0x47184c7044c4044e306c18c63180020000), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 538257109) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 9571329497
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f43c100f4ffc03f0cfc0304c3c0fc0ff003c003030c0f3033c0f3c
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0fff0cc0f3c3ff030ffbc030cf80fd0ff403e03fbcc3
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 10211329497
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0fc0ff030f00f000c0c303cc0cf0
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3d0cf43c133f0ffc030403d
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccc0fe0ff403e0cf83fe
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 10275329497
noncomputable def c1796tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000fc033f03cfc030f0000c030303c0c0f0f0
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0fff000c103f0433fc3ffc030fc00ff00ffc
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1796tll c1796tlr
noncomputable def c1796trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e0c0f8033e0ccf83ffd00ff433fd03ff4003e
noncomputable def c1796trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3c30cf00ff80ffe3c03cf0cf
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1796t⟩
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tll.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlr.values = true := by
  decide +kernel
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trl.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trr.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 15395489497
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c103f0400c1cc3f3f001c030703f0f0fc03030000c3003000fc030fc
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f03fc00f803fec0ffb00fdf000bffc1f3f04ffc1003f4003e
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 15395649497
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103f07f00100007000100307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f03f000f803fec0ffb00fd0000bffc1f3f04ffc1003f7c002
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 15395809497
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc1fc00400c1c0307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f03f000f803fec0ff80002c000800fd3ff07ffc1c03f7c002
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15396289497
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00400c13cff003fc0cff3f3fc3c3f003f00c3f0f030000c03030fc0c3f0fc
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc0fc03fe3c0fc30fff0008f0fdfc3f400fd3c0f7f03d0c3f4003e
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 15396449497
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3c0ffc00203f0400fd000f8f001fc00403f0000c030300c3f000c1
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 15396609497
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f030fc3c3f3f030000c030303c0c003f0
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f40fc13c0f7f0010cff0f3fcfcff000c1
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1802tll c1802tlr
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fcf03ffc0f803fefc0fc303efc008003ef000830fd3c3f7f0fd3c008f03e
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 15397089497
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff030fc3c3f3f0fc00fc0f3f0000c03030cc0c3f3f0
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c103f07f03d3fff3fffcfcff00ffc0fff3f001
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffbfffdf00c8003efcff43ffd3c3f7f0fd3cff4fffd
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff3ff0fffcfffffc3fc33ff3c0fff03f3c3fcf3ff
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 15397249497
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff8f03ff00c800fd300c8003e003073001fc00403f0000c030300c3f00fc1
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 15397409497
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f000f803fe3c0cbc032cc0cbf03203f07f0010030403f0000c030300c3f000fd
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 15397889497
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f030fc3c3f3f0f0000c030303c3c003f0
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307fffcfc0043ffc3cff3f3fc03ff0fffc
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1806tll c1806tlr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c8f3fdfcff7f0fdfc0f400fd3c3f433fd
noncomputable def c1806trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff00ff8f03ffc0fff0ff
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trl.values = true := by
  decide +kernel
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trr.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 15398049497
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff030fc3c3f3f0fc00fc0f3f0000c03030cc0c3f3f0
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d003f4f0c1fc3040fc1ffff3f00103ff03ffc3fff000c1
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03e00ffbfffdf00c8003efcff43ffd3c3f7f0fd3cff4fffd
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff3ff0fffcfffffc3fc33ff3c0fff03f3c3fcf3ff
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 15398209497
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7f001003040fc10c3f0f0fc000c0303000fc3f0fc
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cffbf3fe3c0fc03fe3c3cbf0f2000f833fe
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 16675489497
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeef2014c56000e865b3480038dc4c5601ddf4004480038dc0000000c8040000077790011377e5b100448000180000000006022b300001805d120000601b34ddf96c4
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225a3bbe79e6968eef9e74b6601dd2f8898800058f9a62000163c002000048e8ae8000123a6988eefcad8ae8000ee948988eefcad4c560000c0800200774be
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536886181) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bbc0018000), (unpackWindows 11 3 5 0x115d12d9cd31226334b4896a62b6cd202240020000), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536886181) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 16675649497
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0400c100007c001c0307c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f03f000f803fec0ff80002c000800fd3ff07ffc1c03f7f002
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 16675809497
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f07cfc10030700c103f07c3f00c3f003f0000c03030c0fc330fc
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff8f03f000f803fec0ffb0002f000b00fdfff0400fd0000bf002
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 16676449497
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8f03f003f7f002000f800c103f0403f0000c030300c3f0f03d
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 16676609497
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04f3fcfcff000c100fc030fc000c03030fc0c033fc
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc03fe3c0fcf0ff000f8f03e3c3f7f0fdfc00bf03e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 16676769497
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3c0fc00fdfc008003e0c3f000c1000c0303000fc00fc1
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 16677089497
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04f3fcfcff000c100fc030fc000c03030fc0c033fc
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00ff8f03f3c3fc003e3c3f7f0fdfc0cbf03e
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 16677249497
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f000f803fef00c800fd300cbf032003073001fc00403f0000c030300c3f00fc1
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 16677409497
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3c0fc00fdfc0c8003e0c3f000c1000c0303000fc00fc1
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16677889497
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f000f800fdfc0c803fe00304f0fcfc3f003f0000c030300c3f00fc1
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 16678049497
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04f3fcfcff000c100fc030fc000c03030fc0c033fc
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00ff8f03f3c3fc003e3c3f7f0fdfc0cbf03e
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 16678369497
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04f3fcfcff000c100fc030fc000c03030fc0c033fc
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00ff8f03f3c3fc003e3c3f7f0fdfc0cbf03e
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 20515329497
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc00fd000f803fe0c3f000c1000c0303000fc00fc1
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 21795329497
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f400c103ff03ffc03f0430fc00ff003f0000c0303003fc033fc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffc33ff0c3fcf0ff3cffc03fe03ff83ffd0cff40ffd000f8f03f
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 23331329497
noncomputable def c1823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0c3cf0f0cfccfc0ff000c0c300fc3ff0
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc103070c1cff0ffcfff03c1
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1823tll c1823tlr
noncomputable def c1823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfefff403e0ff73fd3ff40fe
noncomputable def c1823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffc00fc033ffbffe000fc3f
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tll.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tlr.values = true := by
  decide +kernel
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trl.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trr.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 23651329497
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f03f000c0c3030f3cfc
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 24291329497
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f03f000c0c3030f3cfc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc33f0fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 24483329497
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff40ffd003040fc1003f430fc0cff003f0000c0303003fc03ffc
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffc30ff3c3fc0fc300ff80ffe3c0fc03ff
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 24547329497
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff00ffc0fc3000f803fe3c0fc00c103f0403f0000c030300c3f000fd
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 25123329497
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff43ffd003040fc1003f433fc03ff003f0000c030300c3f03ffc
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffc30ff3c3fc0ff300ff80ffe3c0fc03ff
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 25187329497
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fe000f803fe03f04fffc0030400fd3cff0f0fc0cff003f0000c030300c3f03ffc
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fcf03f0fff80ff3fc0fc03ff
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
