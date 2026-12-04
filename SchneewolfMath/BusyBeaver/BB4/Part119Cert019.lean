import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1519M : Machine 4 := unpackMachine4 15148161597
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e03043c130cbcfc3ff00fc00c03f033f3ffc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 17708161597
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 18988161597
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e30cbc3230fbcfc03040fc00c03f033f03c1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffef3f83fefffbc3f
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21548161597
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 24108161597
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 25388161597
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 4972161597
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc13c3f000c1c030430fc000c000fcc03f330fc
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbf032000f8303233f043fc1cff04f032
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ffb30fe00ff8c0fe3c0f800fec03f830fe
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cc3cf0cf3c03cf00fcf03f330fcf03cf
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 6252161597
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c8003ecff04cfc10ff04303203f0400c1c030700fc000c000fc3c3f30fc1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfccf3f000fc0fccc3f33033cc3fe000cc03fe0c3fb30fec0ff803f3
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 8812161597
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00c03300cf00fc
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc3203043c130c8f32
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 11372161597
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 12652161597
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc03043c1f3f03fc00c00fc33f0ffc
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbcf23ccbf3233c8ff2
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3c30f003cc0ff03cf0f
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 15212161597
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3200f80c10f04c32f3f0ffc00c00fc33f3ffc
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 17772161597
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c32f0c803ef3f00c100c00fc33f03c1
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 21612161597
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 24172161597
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 25452161597
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c32f0c803ef3f00c100c00fc33f03c1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 2476161597
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803e30c80c10f07c320ff0cfcf3f00fc00c03f0c3f33fc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fff30fccff30f3c3fe3ff8cfef0f80fef3fbffe
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 5036161597
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8000123800245a748eaade0000e08044800038292de0000e080001e2d3820000000c806b2580078bc7d56001e2f000200078a40000000060000045a71809496001e2f000034e3201
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f5900f192f4bea03c64be52900f192f4bea001d71800000f1693aca403c64be52900075c6aca4001d7180449e2d79eac960001e79f55800079e225e03c6ad9f5900075c6
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552686970782) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5b169c0038000), (unpackWindows 11 3 5 0x97d5f59565294a444bdf55d64b949602240020000), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552686970782) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 6316161597
noncomputable def c1537tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc4010000111c3100536cd0001d74c10b4c00075db1e2d30001d76c10b60026174e1e2d800985d380000000000c0000005d11c3000001000075cb136d800985d38
noncomputable def c1537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4db3400004c7800001d7447020001000002c3800045d11cb0e0042c00001c09b353000007022de2c985d7985b78b26175e612d36c985d7984b4db00000702
noncomputable def c1537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147395333729) c1537tll c1537tlr
noncomputable def c1537trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6de2c00094e19e2de00984b764db7802612dd8b78b000253866d83800098548b4db0001cd5e78b4c00006c9842d30075db462d8380009854842de00984b76
noncomputable def c1537trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4db600007397db78b0075d84f10b600007397de2d80001ce5f2d36c01d760dc010b0075d84f0000001d7444cb60e0000141f6d8380000507cb78b0075d84f
noncomputable def c1537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426146655111427) c1537trl c1537trr
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1147250430750) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x2610075c75d10002574470001c0000), (unpackWindows 17 3 6 0x136de78b7842de2d36d36d878b6042d878b4c42d36d838b60e4db35b78b2de2c010b000100000), c1537t⟩
theorem c1537tll_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tll.values = true := by
  decide +kernel
theorem c1537tlr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tlr.values = true := by
  decide +kernel
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147395333729) c1537tll c1537tlr (by decide +kernel) c1537tll_closed c1537tlr_closed
theorem c1537trl_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537trl.values = true := by
  decide +kernel
theorem c1537trr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537trr.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426146655111427) c1537trl c1537trr (by decide +kernel) c1537trl_closed c1537trr_closed
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1147250430750) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 8876161597
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc0cf0f3c00c03300fc3f3c
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbf3233cbcf230cbc32fff00c10f04f32
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf0fcc0cf3ffbffe03ccccf
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 11436161597
noncomputable def c1539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c1539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1539tll c1539tlr
noncomputable def c1539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fffef3f83fe3ff83f3
noncomputable def c1539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1539trl c1539trr
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1539t⟩
theorem c1539tll_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tll.values = true := by
  decide +kernel
theorem c1539tlr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tlr.values = true := by
  decide +kernel
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1539tll c1539tlr (by decide +kernel) c1539tll_closed c1539tlr_closed
theorem c1539trl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539trl.values = true := by
  decide +kernel
theorem c1539trr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539trr.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1539trl c1539trr (by decide +kernel) c1539trl_closed c1539trr_closed
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 12716161597
noncomputable def c1540tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c1540tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c1540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1540tll c1540tlr
noncomputable def c1540trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1540trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0fcc00f303cf0f
noncomputable def c1540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1540trl c1540trr
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540tll_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tll.values = true := by
  decide +kernel
theorem c1540tlr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tlr.values = true := by
  decide +kernel
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1540tll c1540tlr (by decide +kernel) c1540tll_closed c1540tlr_closed
theorem c1540trl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540trl.values = true := by
  decide +kernel
theorem c1540trr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540trr.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1540trl c1540trr (by decide +kernel) c1540trl_closed c1540trr_closed
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 15276161597
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f203043c130cbcfc3ff00fc00c03f033f3ffc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 17836161597
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 19116161597
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f230cbc3200fbcfc03040fc00c03f033f03c1
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffffef0cc3fe33fbcfe3ff83f3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 21676161597
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320fc83c1fff00c130cbcfc0ff00fc00c03f033f0ffc
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83f30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 24236161597
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 25516161597
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc3233f3cfc00c03f003f00c1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fef0f80fe33f8ffe
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 1068329297
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1003300c00c00f0c3c00c1
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f80fec3fbc32c334ccd30c803e
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 1196329297
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373c13f040cd03070c100c000cc0303c1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f80fec3fb0f230cbc3203c803e
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 1068329397
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd03340c10f04ccd033030ccc3000c00c00f0c0330cc
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300ccf3e03f8c3330fbcf200fbf32f0c8f3233c833e
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 428329597
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343fc030433c00c033000f00fc
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c33e030cff230c8f3233c803e
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 24748353217
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc80cd00c033003043cd
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c300f833e030c03f
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 44369217
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cf8f3233c8ff203343cd00c03300304c32
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 7788393217
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cf0000c00c30003c000c1
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc83c323f0c830320f33433cd0ff34f032
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8fff2000f8fcf20fcc8ff323c3c8f3f2
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 20588393217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c8f0f20cf343fcd0c0c803c1003340cf0000c000f00030430cd
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00fe033f803030c0f8333e3cfc8fff2000f83f3e
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 172393217
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf830303340300304c32
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 7916393217
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cd0333403c1000c00c300030400cd
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc833323ccc83c320ff3430323c0c8fc32
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8fff2000f8fcf2003c8f0f2033c8f3f2
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c00fe0f0f8333e0fcf80cfe
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 20716393217
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8f0f20ff3430323c0c800cd0c33400c1000c00cf000f0433cd
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f003f80cfe00c0c303e0ccf8fff23f3c8f3f2000f83f3e
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1580393217
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030cc3200c00c1033403e
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 7980393217
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030cc3200c00c1033403e
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14380393217
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c300304c32
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 20780393217
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f23f3c830320cf343fcd3c0c803c1003340cf0000c000f00030430cd
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0cc300c0c00c3000fc3f3e003f8303e3ffc8003e0ccf80cfe
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 428393217
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0c0ccf23fc803e0f34c3200c00c10334f32
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 492393217
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83033fc8f3233c803e30c83cd00c80c100c00010334332
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 556393217
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf830333c8ff200f803230c80cd00c00c10f34f32
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 812393217
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc03ec0fb333c337cc103370c100c00c13304c32
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 2220393217
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3040cdc3370c100c30300304cc1
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c0f8333cccff33
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 2348393217
noncomputable def c1567tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2612001e51538480079450000000c80400049632010008001e49538a00076c8c628001db2309a00076c8000000006000001e4b1802628001db2004a00ef6c8
noncomputable def c1567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11203be57404480003824e3003b714718c00edc51000877b714404c00edc51c27003b714538480edc51c262001e51498480edc51c61203b714498c00edc51
noncomputable def c1567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3402822089029) c1567tll c1567tlr
noncomputable def c1567trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc630001d2d804c00ef4b6c270001d2d898c00074b64e30001d2db184800089ec26200022780021e4b48e4c620000e08002000048e4e12000227804480f2bae
noncomputable def c1567trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x138480f2a47c61203ca91f18c00f2a27000877ca89c98480f2a47c27003ca89c98c00f2a27226e001df2800000f2593013003ca89d38c00f2a27
noncomputable def c1567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 654043019454) c1567trl c1567trr
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339471291266) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf201de792c0038000), (unpackWindows 12 3 5 0xc6309c6098c6138013184c7184a709261202240020000), c1567t⟩
theorem c1567tll_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tll.values = true := by
  decide +kernel
theorem c1567tlr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tlr.values = true := by
  decide +kernel
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3402822089029) c1567tll c1567tlr (by decide +kernel) c1567tll_closed c1567tlr_closed
theorem c1567trl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trl.values = true := by
  decide +kernel
theorem c1567trr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trr.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 654043019454) c1567trl c1567trr (by decide +kernel) c1567trl_closed c1567trr_closed
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339471291266) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 3628393217
noncomputable def c1568tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12d46ed4a40020007a25000146ed4a400051a3201759c7a377600000003201000146ed4449671e8ddd855947a37761d651e8ddd800147a37760000000018000007a346000021e8ddd825947a377615671e8ddd8
noncomputable def c1568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4480f1a6502ac03c5d46cab00f1751b3ac001dd45d670007a4db3a6001e93404b00f1751259c001e936cab51bb539b3ad46ed4e404b51bb539b2ad46ed4a6ceb51bb52902ad46ed4e55670007a4d
noncomputable def c1568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45988164905) c1568tll c1568tlr
noncomputable def c1568trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x147a353b889c80078d25272001e34896700079c6029203d32daca480f4cb6559c001e71ace9800099e00087a35239d67000099e74e60000e0aca480f1a6501120000e0ace980003820008000123804480f4cb6
noncomputable def c1568trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d6700f4b4f259c03d2d3d56700f4b4fb2ac03d1aec04b00f46bb02ac03d1aeeceb00f46bb559478d2c9c0051e34b27259478d2c9c00000f469355947a353b9d651e8d4ee000878d2c9dd651e34b27
noncomputable def c1568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 645619307758) c1568trl c1568trr
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44158622309) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf401e27a340038000), (unpackWindows 17 3 5 0x59d6b2ac055804b59d3759cab389673aca55944b280055949029202240020000), c1568t⟩
theorem c1568tll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tll.values = true := by
  decide +kernel
theorem c1568tlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlr.values = true := by
  decide +kernel
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45988164905) c1568tll c1568tlr (by decide +kernel) c1568tll_closed c1568tlr_closed
theorem c1568trl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trl.values = true := by
  decide +kernel
theorem c1568trr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trr.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 645619307758) c1568trl c1568trr (by decide +kernel) c1568trl_closed c1568trr_closed
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44158622309) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 4908393217
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d9e03b6d26d6780edb497d9e001e0f6d67800783d259e03b6d240020007825b3de001e0f40000003201000000006000001e0b1800001058c804967800783d
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8782d23acf7800079e7bde0000e0acf78000382000800012380021dadb49011203b6155f6b00edb49b3ec03b6d2496b00edb49b5ac03b6d240448000382
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20133632841) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7da4001db0ad6900076c2012c03b5edacf900076c225a4001db0896b00077b67dac001ded896780077b6b59e0001e7804480f0aaeb3ec001dedad6b00077b6
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f6b00f093fb5ac03c24fc04b00f093fb3ec03c24fc96b00f093f259e03c24fdf6780f093f012403b5b0800000f0593000876c249ed6780f093f
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591229122242) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158086850462) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf001da782c0038000), (unpackWindows 12 3 5 0xb5acfb5896b59f6012d6b3df6792cfb3de02240020000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20133632841) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591229122242) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158086850462) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 6188393217
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3343c10334ccd3fc3ff000c00f00fc00c1
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc323f37fcd30c8f32
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1570tll c1570tlr
noncomputable def c1570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fcfcc30f3c3f0f3fff833303cc3f3
noncomputable def c1570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1570trl c1570trr
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570trl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570trl.values = true := by
  decide +kernel
theorem c1570trr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570trr.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1570trl c1570trr (by decide +kernel) c1570trl_closed c1570trr_closed
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 8748393217
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd0c33400c1000c00c30033c003c1
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc8fc320ccc8f0320cf343fcd0c0c83c32
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1571tll c1571tlr
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c033300c3c00fe0ccf83f3e033f80c3e000f8303e3cfc8ff323c3c8fcf23ffc83c3e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 10028393217
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334c0df0340cd03043c100c00f0000400d
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230cbc323f37fcd00c8332
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbf3e03f8cfef0f833effc803e30f8f3e
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccc00f3ffbffe00ccc0f
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 11308393217
noncomputable def c1573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3343c100c00f003040cd
noncomputable def c1573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc32ff3403230c8f32
noncomputable def c1573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1573tll c1573tlr
noncomputable def c1573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8333
noncomputable def c1573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1573trl c1573trr
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573tll_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tll.values = true := by
  decide +kernel
theorem c1573tlr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tlr.values = true := by
  decide +kernel
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1573tll c1573tlr (by decide +kernel) c1573tll_closed c1573tlr_closed
theorem c1573trl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573trl.values = true := by
  decide +kernel
theorem c1573trr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573trr.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1573trl c1573trr (by decide +kernel) c1573trl_closed c1573trr_closed
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 12588393217
noncomputable def c1574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c100c00f003040cd
noncomputable def c1574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1574tll c1574tlr
noncomputable def c1574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1574trl c1574trr
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tll_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tll.values = true := by
  decide +kernel
theorem c1574tlr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tlr.values = true := by
  decide +kernel
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1574tll c1574tlr (by decide +kernel) c1574tll_closed c1574tlr_closed
theorem c1574trl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574trl.values = true := by
  decide +kernel
theorem c1574trr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574trr.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1574trl c1574trr (by decide +kernel) c1574trl_closed c1574trr_closed
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 15148393217
noncomputable def c1575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00c10f07cf000c00f033c0ff0
noncomputable def c1575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8f32fccbfcdf3343cd3f34c32
noncomputable def c1575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1575tll c1575tlr
noncomputable def c1575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1575trl c1575trr
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tll_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tll.values = true := by
  decide +kernel
theorem c1575tlr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tlr.values = true := by
  decide +kernel
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1575tll c1575tlr (by decide +kernel) c1575tll_closed c1575tlr_closed
theorem c1575trl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trl.values = true := by
  decide +kernel
theorem c1575trr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trr.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1575trl c1575trr (by decide +kernel) c1575trl_closed c1575trr_closed
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 17708393217
noncomputable def c1576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3343c100c00f003040cd
noncomputable def c1576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f32ff34c32f0cbf32
noncomputable def c1576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1576tll c1576tlr
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe0ff8ffe0ccccfefcf80fe0cf803e30fbc3e3cfbcfe
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576tll_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tll.values = true := by
  decide +kernel
theorem c1576tlr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tlr.values = true := by
  decide +kernel
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1576tll c1576tlr (by decide +kernel) c1576tll_closed c1576tlr_closed
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 21548393217
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323c3c833cd0ff34303200f0400cd000c00cf00030430cd
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00fe033f803330c0f8333e3cfc8fff2000f83f3e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 22828393217
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3343c100c00f003040cd
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f32ff34c32f0cbf32
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1578tll c1578tlr
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe0ff8ffe0ccccfefcf80fe0cf803e30fbc3e3cfbcfe
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 24108393217
noncomputable def c1579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3343c100c00f003040cd
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f32ff34c32f0cbf32
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1579tll c1579tlr
noncomputable def c1579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tll.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tlr.values = true := by
  decide +kernel
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trl.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trr.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 25388393217
noncomputable def c1580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd03043c100c00f00fc00cd
noncomputable def c1580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1580tll c1580tlr
noncomputable def c1580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c1580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1580trl c1580trr
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580tll_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tll.values = true := by
  decide +kernel
theorem c1580tlr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tlr.values = true := by
  decide +kernel
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1580tll c1580tlr (by decide +kernel) c1580tll_closed c1580tlr_closed
theorem c1580trl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trl.values = true := by
  decide +kernel
theorem c1580trr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trr.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1580trl c1580trr (by decide +kernel) c1580trl_closed c1580trr_closed
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 1132393217
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0ccccf23fc803e0f34c3200c00c10334f32
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8876393217
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33430cd0333403c1000c00c300030400cd
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc833323ccc83c320ff3430323c0c8fc32
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1582tll c1582tlr
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c033300c3c00fe0ccf83f3e033f80c3e000f8303e3cfc8f0f2033c8fcf23ffc83c3e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 21676393217
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c80cf20ff3430323c0c800cd0c33400c1000c00cf000f0433cd
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00fe033f803330c0f8333e3cfc8fff2000f83f3e
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 7724409597
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ffc0304f3c00c033030f0cfc
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e033cff230c8f3233c803e
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 20524409597
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1395be779e45e56f9de791795822f9e4011208be791395822f9e40112f9de79004a800089c4e6a00022700003e7769000000000600000022f690000179dda4179a800089c
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048e000808bd2d93958000382caf2001eab404480003825e560000e080004eed2010008001ea9400000032014e5779de791795de779e4000117b480489c8007aad
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18486884836) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32bcde775ce011317cf37b2bcbe775cecaf208bd73889cbe775ce227379dd73889c80005c6caf200017193958011cbe000979dd2d80448011cbe5e5600472f889c822f5ce
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89c80117d7caf20045f5f2bccef3bafcaf317ceebc89ccef3baf00080045f5c00245f3ba700093bcee9d395cef3cde5e5717cf378044cef3cde5e573bcf37889cc5f3baf
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345874509022) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602371254) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179ddf3bcef38be600441178000), (unpackWindows 7 3 5 0x195e489caf2b4e5602240020000), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18486884836) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345874509022) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602371254) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 12588433217
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03f803e30f803330c80fd33f40c100c00f00f07c32
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 24748433217
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c80fd00c033003043fd
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0cf83c330fc0ff
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 25388433217
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e30cbc3230f80fd33f40c100c03f00f07cfd
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcffef3f83fefffbc3f
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 1324449397
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80f0f3c0fbf032000f830fe3c3f40fc1003f433cc000c003f0003043032
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 3884449397
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c3f803fe000fbf03200fc8f03e3c3f40fc1003f433cc000c003f0003043032
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 7724449397
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1120000e088979eabac5225ebaaeb140025659aa500012b348040020007aa5225e001eb140001ead201011355d64f0000000320100015959a400000000180000003d5a400004b35690011203d64f000066ad201
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22eb2b27225ebaca3980021eb2b270112bacb368044d6597d601127acb3688979eb28e64be355d572800256564b64be203d572800200f54b600080001238897800089e00092cd52d804480077d6
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303656792962) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15966b2b4b35aaea03d57591eb25d567aac0038000), (unpackWindows 4 3 5 0x225e02240020000), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303656792962) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 10284449397
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c660000e080025e9bbcd01120000e088989eebbcd0008001ee948988007bcd2262bbaef340006eed2010000000c8040001eed201011203de9100000000180000003dda400005377690011375de910000530f201
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22ef4c272262bbd27b80021ef4c270126bbd3788044de9b8de01267bd37888989ef49ee4c6775dd7480025e989be4c6603dd74800200f74b600017a61e48898800099e00094ddd2d804480078de
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a6ef4c5377baee03dd77a1ef45dd67bac0038000), (unpackWindows 4 3 5 0x226202240020000), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 14124449397
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12fb80f55c8012f55e57212f4e57993c4bd355e64f0044e57993c012e03d572004480f593c4bd203d64f000055796900000000060000000f5690000195e5a40044d57993c
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f2bcdd225ebcaf3748979eabcdd7a5e001eb140021eabcdd7a5e7aaf3740002f2d2010008001ea940000003201012f95e57212fbe5795c800007ab48048978007ac5
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304551724488) c1593tll c1593tlr
noncomputable def c1593trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200f54b6000955e52d8897e5794ae225f55e52b9e97d5794ae7a5f95e52b9e97800089e225e03d52b8002000048e01120000e092f88000382225e0002279e9780f54ae
noncomputable def c1593trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225ebccae9de97af32ba7225e7acae9de979eb2ba70008bccae9c044af2b7e64bd2bcadf980449eab7e60112001df592f480077d64bd27aadf980021eb2ba7
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 643273910) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102301736157) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e6abc80f55e567aac0038000), (unpackWindows 6 3 5 0x1e97912f4bd202240020000), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304551724488) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trl.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593trr.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 643273910) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102301736157) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
