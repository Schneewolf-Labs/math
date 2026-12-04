import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5170M : Machine 4 := unpackMachine4 14465815497
noncomputable def c5170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f0fc3f23337ccd330ff3c33f033c00c3c303cf00f1
noncomputable def c5170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5170t⟩
theorem c5170t_closed : every (GhostNGram.checkLocal c5170M c5170S 1) c5170t.values = true := by
  decide +kernel
noncomputable def c5170 : VerifiedNonhalting4 := ⟨c5170M,
  GhostNGram.check_neverHalts c5170M c5170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5170t_closed)⟩
noncomputable def c5171M : Machine 4 := unpackMachine4 14529815497
noncomputable def c5171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3034ffcfcf0cfcf3f3ffc
noncomputable def c5171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c5171tll c5171tlr
noncomputable def c5171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ff343f2300fccd3c37f0d3334fcd
noncomputable def c5171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcfc3fc0ccc3f30ffc3
noncomputable def c5171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c5171trl c5171trr
noncomputable def c5171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5171tl c5171tr
noncomputable def c5171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5171t⟩
theorem c5171tll_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tll.values = true := by
  decide +kernel
theorem c5171tlr_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tlr.values = true := by
  decide +kernel
theorem c5171tl_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c5171tll c5171tlr (by decide +kernel) c5171tll_closed c5171tlr_closed
theorem c5171trl_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171trl.values = true := by
  decide +kernel
theorem c5171trr_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171trr.values = true := by
  decide +kernel
theorem c5171tr_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c5171trl c5171trr (by decide +kernel) c5171trl_closed c5171trr_closed
theorem c5171t_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5171tl c5171tr (by decide +kernel) c5171tl_closed c5171tr_closed
noncomputable def c5171 : VerifiedNonhalting4 := ⟨c5171M,
  GhostNGram.check_neverHalts c5171M c5171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5171t_closed)⟩
noncomputable def c5172M : Machine 4 := unpackMachine4 14657815497
noncomputable def c5172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c5172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc03c7cfc3cf3f3c33f0ffc
noncomputable def c5172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c5172tll c5172tlr
noncomputable def c5172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330c3f20f34fcdff37c03
noncomputable def c5172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fff0cc3ff0fcf3f
noncomputable def c5172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c5172trl c5172trr
noncomputable def c5172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5172tl c5172tr
noncomputable def c5172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5172t⟩
theorem c5172tll_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tll.values = true := by
  decide +kernel
theorem c5172tlr_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tlr.values = true := by
  decide +kernel
theorem c5172tl_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c5172tll c5172tlr (by decide +kernel) c5172tll_closed c5172tlr_closed
theorem c5172trl_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172trl.values = true := by
  decide +kernel
theorem c5172trr_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172trr.values = true := by
  decide +kernel
theorem c5172tr_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c5172trl c5172trr (by decide +kernel) c5172trl_closed c5172trr_closed
theorem c5172t_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5172tl c5172tr (by decide +kernel) c5172tl_closed c5172tr_closed
noncomputable def c5172 : VerifiedNonhalting4 := ⟨c5172M,
  GhostNGram.check_neverHalts c5172M c5172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5172t_closed)⟩
noncomputable def c5173M : Machine 4 := unpackMachine4 14785815497
noncomputable def c5173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf30fc8ccdf337c3333f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c5173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5173t⟩
theorem c5173t_closed : every (GhostNGram.checkLocal c5173M c5173S 1) c5173t.values = true := by
  decide +kernel
noncomputable def c5173 : VerifiedNonhalting4 := ⟨c5173M,
  GhostNGram.check_neverHalts c5173M c5173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5173t_closed)⟩
noncomputable def c5174M : Machine 4 := unpackMachine4 14977815497
noncomputable def c5174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fc3f23337ccd33cff3c33f033c00c3c303cf00f1
noncomputable def c5174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5174t⟩
theorem c5174t_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174t.values = true := by
  decide +kernel
noncomputable def c5174 : VerifiedNonhalting4 := ⟨c5174M,
  GhostNGram.check_neverHalts c5174M c5174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5174t_closed)⟩
noncomputable def c5175M : Machine 4 := unpackMachine4 15105815497
noncomputable def c5175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0cf0f3c00c3c30f0f3f3c
noncomputable def c5175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccff0fcbc3303c4ccdf334cf3
noncomputable def c5175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5175tl c5175tr
noncomputable def c5175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5175t⟩
theorem c5175tl_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175tl.values = true := by
  decide +kernel
theorem c5175tr_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175tr.values = true := by
  decide +kernel
theorem c5175t_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5175tl c5175tr (by decide +kernel) c5175tl_closed c5175tr_closed
noncomputable def c5175 : VerifiedNonhalting4 := ⟨c5175M,
  GhostNGram.check_neverHalts c5175M c5175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5175t_closed)⟩
noncomputable def c5176M : Machine 4 := unpackMachine4 15169815497
noncomputable def c5176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffc33f0f3cfcf3cfcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c5176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3f2f0ccfcdf3343cdff34cf3
noncomputable def c5176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5176tl c5176tr
noncomputable def c5176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5176t⟩
theorem c5176tl_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176tl.values = true := by
  decide +kernel
theorem c5176tr_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176tr.values = true := by
  decide +kernel
theorem c5176t_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5176tl c5176tr (by decide +kernel) c5176tl_closed c5176tr_closed
noncomputable def c5176 : VerifiedNonhalting4 := ⟨c5176M,
  GhostNGram.check_neverHalts c5176M c5176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5176t_closed)⟩
noncomputable def c5177M : Machine 4 := unpackMachine4 15297815497
noncomputable def c5177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0f3c00c3c300cf3f3c
noncomputable def c5177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3f3343f233cfc3f
noncomputable def c5177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5177tl c5177tr
noncomputable def c5177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5177t⟩
theorem c5177tl_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177tl.values = true := by
  decide +kernel
theorem c5177tr_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177tr.values = true := by
  decide +kernel
theorem c5177t_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5177tl c5177tr (by decide +kernel) c5177tl_closed c5177tr_closed
noncomputable def c5177 : VerifiedNonhalting4 := ⟨c5177M,
  GhostNGram.check_neverHalts c5177M c5177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5177t_closed)⟩
noncomputable def c5178M : Machine 4 := unpackMachine4 14465823497
noncomputable def c5178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5178tll c5178tlr
noncomputable def c5178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffc3f00ff03f30fc3f
noncomputable def c5178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5178trl c5178trr
noncomputable def c5178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5178tl c5178tr
noncomputable def c5178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5178t⟩
theorem c5178tll_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tll.values = true := by
  decide +kernel
theorem c5178tlr_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tlr.values = true := by
  decide +kernel
theorem c5178tl_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5178tll c5178tlr (by decide +kernel) c5178tll_closed c5178tlr_closed
theorem c5178trl_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178trl.values = true := by
  decide +kernel
theorem c5178trr_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178trr.values = true := by
  decide +kernel
theorem c5178tr_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5178trl c5178trr (by decide +kernel) c5178trl_closed c5178trr_closed
theorem c5178t_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5178tl c5178tr (by decide +kernel) c5178tl_closed c5178tr_closed
noncomputable def c5178 : VerifiedNonhalting4 := ⟨c5178M,
  GhostNGram.check_neverHalts c5178M c5178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5178t_closed)⟩
noncomputable def c5179M : Machine 4 := unpackMachine4 14529823497
noncomputable def c5179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5179tll c5179tlr
noncomputable def c5179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffc3f00ff03f30fc3f
noncomputable def c5179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5179trl c5179trr
noncomputable def c5179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5179tl c5179tr
noncomputable def c5179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5179t⟩
theorem c5179tll_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tll.values = true := by
  decide +kernel
theorem c5179tlr_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tlr.values = true := by
  decide +kernel
theorem c5179tl_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5179tll c5179tlr (by decide +kernel) c5179tll_closed c5179tlr_closed
theorem c5179trl_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179trl.values = true := by
  decide +kernel
theorem c5179trr_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179trr.values = true := by
  decide +kernel
theorem c5179tr_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5179trl c5179trr (by decide +kernel) c5179trl_closed c5179trr_closed
theorem c5179t_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5179tl c5179tr (by decide +kernel) c5179tl_closed c5179tr_closed
noncomputable def c5179 : VerifiedNonhalting4 := ⟨c5179M,
  GhostNGram.check_neverHalts c5179M c5179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5179t_closed)⟩
noncomputable def c5180M : Machine 4 := unpackMachine4 14657823497
noncomputable def c5180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031f3f0ffcfff00f1
noncomputable def c5180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5180tll c5180tlr
noncomputable def c5180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ff340f20fcbccd3c37f0d3334fcd
noncomputable def c5180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff30ffc330fcf3f
noncomputable def c5180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5180trl c5180trr
noncomputable def c5180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5180tl c5180tr
noncomputable def c5180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5180t⟩
theorem c5180tll_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tll.values = true := by
  decide +kernel
theorem c5180tlr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tlr.values = true := by
  decide +kernel
theorem c5180tl_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5180tll c5180tlr (by decide +kernel) c5180tll_closed c5180tlr_closed
theorem c5180trl_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180trl.values = true := by
  decide +kernel
theorem c5180trr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180trr.values = true := by
  decide +kernel
theorem c5180tr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5180trl c5180trr (by decide +kernel) c5180trl_closed c5180trr_closed
theorem c5180t_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5180tl c5180tr (by decide +kernel) c5180tl_closed c5180tr_closed
noncomputable def c5180 : VerifiedNonhalting4 := ⟨c5180M,
  GhostNGram.check_neverHalts c5180M c5180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5180t_closed)⟩
noncomputable def c5181M : Machine 4 := unpackMachine4 14785823497
noncomputable def c5181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5181tll c5181tlr
noncomputable def c5181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5181trl c5181trr
noncomputable def c5181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5181tl c5181tr
noncomputable def c5181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5181t⟩
theorem c5181tll_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tll.values = true := by
  decide +kernel
theorem c5181tlr_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tlr.values = true := by
  decide +kernel
theorem c5181tl_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5181tll c5181tlr (by decide +kernel) c5181tll_closed c5181tlr_closed
theorem c5181trl_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181trl.values = true := by
  decide +kernel
theorem c5181trr_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181trr.values = true := by
  decide +kernel
theorem c5181tr_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5181trl c5181trr (by decide +kernel) c5181trl_closed c5181trr_closed
theorem c5181t_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5181tl c5181tr (by decide +kernel) c5181tl_closed c5181tr_closed
noncomputable def c5181 : VerifiedNonhalting4 := ⟨c5181M,
  GhostNGram.check_neverHalts c5181M c5181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5181t_closed)⟩
noncomputable def c5182M : Machine 4 := unpackMachine4 14913823497
noncomputable def c5182tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52caa1d00003c2a87400059542816ce2000df80000000328100018550a04003e1546946ce237d1f60003800369400000000600ed48000180000f6551a51b38d1f47d8
noncomputable def c5182tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d2ca9d301da3c2a74ced980788aa0000aa14e08ed9be968aa01da000123c0768df4b4d01db47d2d34ed9806fa45000efa594d400380785353b66fa3e9140000065382
noncomputable def c5182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809616933) c5182tl c5182tr
noncomputable def c5182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf0fa5a8fa0df4c2a96551f47806f1e154b280018000), (unpackWindows 4 3 5 0x3b6603b40038000), c5182t⟩
theorem c5182tl_closed : every (GhostNGram.checkLocal c5182M c5182S 2) c5182tl.values = true := by
  decide +kernel
theorem c5182tr_closed : every (GhostNGram.checkLocal c5182M c5182S 2) c5182tr.values = true := by
  decide +kernel
theorem c5182t_closed : every (GhostNGram.checkLocal c5182M c5182S 2) c5182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809616933) c5182tl c5182tr (by decide +kernel) c5182tl_closed c5182tr_closed
noncomputable def c5182 : VerifiedNonhalting4 := ⟨c5182M,
  GhostNGram.check_neverHalts c5182M c5182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5182t_closed)⟩
noncomputable def c5183M : Machine 4 := unpackMachine4 14977823497
noncomputable def c5183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5183tll c5183tlr
noncomputable def c5183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5183trl c5183trr
noncomputable def c5183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5183tl c5183tr
noncomputable def c5183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5183t⟩
theorem c5183tll_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tll.values = true := by
  decide +kernel
theorem c5183tlr_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tlr.values = true := by
  decide +kernel
theorem c5183tl_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5183tll c5183tlr (by decide +kernel) c5183tll_closed c5183tlr_closed
theorem c5183trl_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183trl.values = true := by
  decide +kernel
theorem c5183trr_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183trr.values = true := by
  decide +kernel
theorem c5183tr_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5183trl c5183trr (by decide +kernel) c5183trl_closed c5183trr_closed
theorem c5183t_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5183tl c5183tr (by decide +kernel) c5183tl_closed c5183tr_closed
noncomputable def c5183 : VerifiedNonhalting4 := ⟨c5183M,
  GhostNGram.check_neverHalts c5183M c5183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5183t_closed)⟩
noncomputable def c5184M : Machine 4 := unpackMachine4 15105823497
noncomputable def c5184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5184tll c5184tlr
noncomputable def c5184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5184trl c5184trr
noncomputable def c5184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5184tl c5184tr
noncomputable def c5184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5184t⟩
theorem c5184tll_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tll.values = true := by
  decide +kernel
theorem c5184tlr_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tlr.values = true := by
  decide +kernel
theorem c5184tl_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5184tll c5184tlr (by decide +kernel) c5184tll_closed c5184tlr_closed
theorem c5184trl_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184trl.values = true := by
  decide +kernel
theorem c5184trr_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184trr.values = true := by
  decide +kernel
theorem c5184tr_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5184trl c5184trr (by decide +kernel) c5184trl_closed c5184trr_closed
theorem c5184t_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5184tl c5184tr (by decide +kernel) c5184tl_closed c5184tr_closed
noncomputable def c5184 : VerifiedNonhalting4 := ⟨c5184M,
  GhostNGram.check_neverHalts c5184M c5184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5184t_closed)⟩
noncomputable def c5185M : Machine 4 := unpackMachine4 15169823497
noncomputable def c5185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c5185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c5185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5185tll c5185tlr
noncomputable def c5185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c5185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c5185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5185trl c5185trr
noncomputable def c5185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5185tl c5185tr
noncomputable def c5185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5185t⟩
theorem c5185tll_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tll.values = true := by
  decide +kernel
theorem c5185tlr_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tlr.values = true := by
  decide +kernel
theorem c5185tl_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5185tll c5185tlr (by decide +kernel) c5185tll_closed c5185tlr_closed
theorem c5185trl_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185trl.values = true := by
  decide +kernel
theorem c5185trr_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185trr.values = true := by
  decide +kernel
theorem c5185tr_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5185trl c5185trr (by decide +kernel) c5185trl_closed c5185trr_closed
theorem c5185t_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5185tl c5185tr (by decide +kernel) c5185tl_closed c5185tr_closed
noncomputable def c5185 : VerifiedNonhalting4 := ⟨c5185M,
  GhostNGram.check_neverHalts c5185M c5185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5185t_closed)⟩
noncomputable def c5186M : Machine 4 := unpackMachine4 15297823497
noncomputable def c5186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031f3f0ffcfff00f1
noncomputable def c5186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5186tll c5186tlr
noncomputable def c5186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ff340f20fcbccd3c37f0d3334fcd
noncomputable def c5186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c5186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5186trl c5186trr
noncomputable def c5186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5186tl c5186tr
noncomputable def c5186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5186t⟩
theorem c5186tll_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tll.values = true := by
  decide +kernel
theorem c5186tlr_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tlr.values = true := by
  decide +kernel
theorem c5186tl_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5186tll c5186tlr (by decide +kernel) c5186tll_closed c5186tlr_closed
theorem c5186trl_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186trl.values = true := by
  decide +kernel
theorem c5186trr_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186trr.values = true := by
  decide +kernel
theorem c5186tr_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5186trl c5186trr (by decide +kernel) c5186trl_closed c5186trr_closed
theorem c5186t_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5186tl c5186tr (by decide +kernel) c5186tl_closed c5186tr_closed
noncomputable def c5186 : VerifiedNonhalting4 := ⟨c5186M,
  GhostNGram.check_neverHalts c5186M c5186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5186t_closed)⟩
noncomputable def c5187M : Machine 4 := unpackMachine4 14088231497
noncomputable def c5187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3c3bf0effc83f23fc830e33340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c5187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5187t⟩
theorem c5187t_closed : every (GhostNGram.checkLocal c5187M c5187S 1) c5187t.values = true := by
  decide +kernel
noncomputable def c5187 : VerifiedNonhalting4 := ⟨c5187M,
  GhostNGram.check_neverHalts c5187M c5187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5187t_closed)⟩
noncomputable def c5188M : Machine 4 := unpackMachine4 14104231497
noncomputable def c5188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c5188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fc0f3f03ff0ff3c033f0fcfc3fff0
noncomputable def c5188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c5188tll c5188tlr
noncomputable def c5188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc80fcd3ff3403cd00334f0cd3f334f3cd
noncomputable def c5188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfc3f0e03cc803f20cc38f03f
noncomputable def c5188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c5188trl c5188trr
noncomputable def c5188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c5188tl c5188tr
noncomputable def c5188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5188t⟩
theorem c5188tll_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188tll.values = true := by
  decide +kernel
theorem c5188tlr_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188tlr.values = true := by
  decide +kernel
theorem c5188tl_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c5188tll c5188tlr (by decide +kernel) c5188tll_closed c5188tlr_closed
theorem c5188trl_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188trl.values = true := by
  decide +kernel
theorem c5188trr_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188trr.values = true := by
  decide +kernel
theorem c5188tr_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c5188trl c5188trr (by decide +kernel) c5188trl_closed c5188trr_closed
theorem c5188t_closed : every (GhostNGram.checkLocal c5188M c5188S 2) c5188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c5188tl c5188tr (by decide +kernel) c5188tl_closed c5188tr_closed
noncomputable def c5188 : VerifiedNonhalting4 := ⟨c5188M,
  GhostNGram.check_neverHalts c5188M c5188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5188t_closed)⟩
noncomputable def c5189M : Machine 4 := unpackMachine4 14107431497
noncomputable def c5189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c5189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fc0f3f03ff0ff3c033f0fcfc3fff0
noncomputable def c5189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c5189tll c5189tlr
noncomputable def c5189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8ffcd000c8f3cd3c334fccd00f340fcd
noncomputable def c5189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfc3f0e00fc80c0e0cc38f03f
noncomputable def c5189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c5189trl c5189trr
noncomputable def c5189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c5189tl c5189tr
noncomputable def c5189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5189t⟩
theorem c5189tll_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189tll.values = true := by
  decide +kernel
theorem c5189tlr_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189tlr.values = true := by
  decide +kernel
theorem c5189tl_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c5189tll c5189tlr (by decide +kernel) c5189tll_closed c5189tlr_closed
theorem c5189trl_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189trl.values = true := by
  decide +kernel
theorem c5189trr_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189trr.values = true := by
  decide +kernel
theorem c5189tr_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c5189trl c5189trr (by decide +kernel) c5189trl_closed c5189trr_closed
theorem c5189t_closed : every (GhostNGram.checkLocal c5189M c5189S 2) c5189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c5189tl c5189tr (by decide +kernel) c5189tl_closed c5189tr_closed
noncomputable def c5189 : VerifiedNonhalting4 := ⟨c5189M,
  GhostNGram.check_neverHalts c5189M c5189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5189t_closed)⟩
noncomputable def c5190M : Machine 4 := unpackMachine4 14110631497
noncomputable def c5190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10c3f03cfc0ffc033f0fcfc3fff00f3c030f0fc3c03330000c3f0300fcc3fcf0
noncomputable def c5190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fc330e0fc380c3f03cc8ffcd00cc8f3cd0333403cd03f3403f2
noncomputable def c5190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c5190tl c5190tr
noncomputable def c5190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c5190t⟩
theorem c5190tl_closed : every (GhostNGram.checkLocal c5190M c5190S 2) c5190tl.values = true := by
  decide +kernel
theorem c5190tr_closed : every (GhostNGram.checkLocal c5190M c5190S 2) c5190tr.values = true := by
  decide +kernel
theorem c5190t_closed : every (GhostNGram.checkLocal c5190M c5190S 2) c5190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c5190tl c5190tr (by decide +kernel) c5190tl_closed c5190tr_closed
noncomputable def c5190 : VerifiedNonhalting4 := ⟨c5190M,
  GhostNGram.check_neverHalts c5190M c5190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5190t_closed)⟩
noncomputable def c5191M : Machine 4 := unpackMachine4 14117031497
noncomputable def c5191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f0ccf80f3e03cc833cd03f3403f2003c43ff00c3f0f0f0000c3f0300cfc0f0cd
noncomputable def c5191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5191t⟩
theorem c5191t_closed : every (GhostNGram.checkLocal c5191M c5191S 2) c5191t.values = true := by
  decide +kernel
noncomputable def c5191 : VerifiedNonhalting4 := ⟨c5191M,
  GhostNGram.check_neverHalts c5191M c5191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5191t_closed)⟩
noncomputable def c5192M : Machine 4 := unpackMachine4 14120231497
noncomputable def c5192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefffbf3e0cf8f3e0ffbccdf3c4ccd03c4030f0c0cfc33c43f2
noncomputable def c5192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5192t⟩
theorem c5192t_closed : every (GhostNGram.checkLocal c5192M c5192S 1) c5192t.values = true := by
  decide +kernel
noncomputable def c5192 : VerifiedNonhalting4 := ⟨c5192M,
  GhostNGram.check_neverHalts c5192M c5192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5192t_closed)⟩
noncomputable def c5193M : Machine 4 := unpackMachine4 14136231497
noncomputable def c5193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc003c7fff0fcfc03ff00c3f03cf0ff3c030f0000c3f030fc3c033f0
noncomputable def c5193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfc3f3e00fc8333e3c0fcffcd00cc8f3cd0333403cd03f340f32
noncomputable def c5193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c5193tl c5193tr
noncomputable def c5193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c5193t⟩
theorem c5193tl_closed : every (GhostNGram.checkLocal c5193M c5193S 2) c5193tl.values = true := by
  decide +kernel
theorem c5193tr_closed : every (GhostNGram.checkLocal c5193M c5193S 2) c5193tr.values = true := by
  decide +kernel
theorem c5193t_closed : every (GhostNGram.checkLocal c5193M c5193S 2) c5193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c5193tl c5193tr (by decide +kernel) c5193tl_closed c5193tr_closed
noncomputable def c5193 : VerifiedNonhalting4 := ⟨c5193M,
  GhostNGram.check_neverHalts c5193M c5193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5193t_closed)⟩
noncomputable def c5194M : Machine 4 := unpackMachine4 14139431497
noncomputable def c5194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fffc030fc0f3f3fcf0000c3f030fc3c3f3f0
noncomputable def c5194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f033f8f03f3ccfc333e3cf34ffcd00fc83f3e
noncomputable def c5194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c5194tl c5194tr
noncomputable def c5194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c5194t⟩
theorem c5194tl_closed : every (GhostNGram.checkLocal c5194M c5194S 2) c5194tl.values = true := by
  decide +kernel
theorem c5194tr_closed : every (GhostNGram.checkLocal c5194M c5194S 2) c5194tr.values = true := by
  decide +kernel
theorem c5194t_closed : every (GhostNGram.checkLocal c5194M c5194S 2) c5194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c5194tl c5194tr (by decide +kernel) c5194tl_closed c5194tr_closed
noncomputable def c5194 : VerifiedNonhalting4 := ⟨c5194M,
  GhostNGram.check_neverHalts c5194M c5194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5194t_closed)⟩
noncomputable def c5195M : Machine 4 := unpackMachine4 14273839497
noncomputable def c5195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c5195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdc3c40cd3ff3ffc03c70cd
noncomputable def c5195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5195tll c5195tlr
noncomputable def c5195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cff2ffcbc03c3c83f2ff3703203cb3f2
noncomputable def c5195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fc33f3c0ff03f0ff33f
noncomputable def c5195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c5195trl c5195trr
noncomputable def c5195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5195tl c5195tr
noncomputable def c5195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5195t⟩
theorem c5195tll_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tll.values = true := by
  decide +kernel
theorem c5195tlr_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tlr.values = true := by
  decide +kernel
theorem c5195tl_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5195tll c5195tlr (by decide +kernel) c5195tll_closed c5195tlr_closed
theorem c5195trl_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195trl.values = true := by
  decide +kernel
theorem c5195trr_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195trr.values = true := by
  decide +kernel
theorem c5195tr_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c5195trl c5195trr (by decide +kernel) c5195trl_closed c5195trr_closed
theorem c5195t_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5195tl c5195tr (by decide +kernel) c5195tl_closed c5195tr_closed
noncomputable def c5195 : VerifiedNonhalting4 := ⟨c5195M,
  GhostNGram.check_neverHalts c5195M c5195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5195t_closed)⟩
noncomputable def c5196M : Machine 4 := unpackMachine4 14465839497
noncomputable def c5196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff0cfc3cf3f3cf3f0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c5196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fff0fc3f3cfff03f00c303ff37ccd0f34fcd0fcbcc3
noncomputable def c5196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5196tl c5196tr
noncomputable def c5196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5196t⟩
theorem c5196tl_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tl.values = true := by
  decide +kernel
theorem c5196tr_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tr.values = true := by
  decide +kernel
theorem c5196t_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5196tl c5196tr (by decide +kernel) c5196tl_closed c5196tr_closed
noncomputable def c5196 : VerifiedNonhalting4 := ⟨c5196M,
  GhostNGram.check_neverHalts c5196M c5196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5196t_closed)⟩
noncomputable def c5197M : Machine 4 := unpackMachine4 14529839497
noncomputable def c5197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c5197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f13037c0d3ff3ffcfcf0cfcf3f0031
noncomputable def c5197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c5197tll c5197tlr
noncomputable def c5197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0f20fcbc030f34fcd0334ccdf337fcd
noncomputable def c5197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff30ffc3ff30ffc300fc33f
noncomputable def c5197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5197trl c5197trr
noncomputable def c5197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c5197tl c5197tr
noncomputable def c5197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5197t⟩
theorem c5197tll_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tll.values = true := by
  decide +kernel
theorem c5197tlr_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tlr.values = true := by
  decide +kernel
theorem c5197tl_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c5197tll c5197tlr (by decide +kernel) c5197tll_closed c5197tlr_closed
theorem c5197trl_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197trl.values = true := by
  decide +kernel
theorem c5197trr_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197trr.values = true := by
  decide +kernel
theorem c5197tr_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5197trl c5197trr (by decide +kernel) c5197trl_closed c5197trr_closed
theorem c5197t_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c5197tl c5197tr (by decide +kernel) c5197tl_closed c5197tr_closed
noncomputable def c5197 : VerifiedNonhalting4 := ⟨c5197M,
  GhostNGram.check_neverHalts c5197M c5197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5197t_closed)⟩
noncomputable def c5198M : Machine 4 := unpackMachine4 14593839497
noncomputable def c5198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3f0f03f3c03f30000c3f0300ccc0f0f0
noncomputable def c5198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fc0f3f0fff03cfc3f3f00ffc3fff0
noncomputable def c5198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c5198tll c5198tlr
noncomputable def c5198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc0f3f0fcfc333f03c0cf03f3ccfc03f23ff340c3203f340ccd0cf34f3cd0ff340303
noncomputable def c5198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c5198tl c5198tr
noncomputable def c5198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c5198t⟩
theorem c5198tll_closed : every (GhostNGram.checkLocal c5198M c5198S 2) c5198tll.values = true := by
  decide +kernel
theorem c5198tlr_closed : every (GhostNGram.checkLocal c5198M c5198S 2) c5198tlr.values = true := by
  decide +kernel
theorem c5198tl_closed : every (GhostNGram.checkLocal c5198M c5198S 2) c5198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c5198tll c5198tlr (by decide +kernel) c5198tll_closed c5198tlr_closed
theorem c5198tr_closed : every (GhostNGram.checkLocal c5198M c5198S 2) c5198tr.values = true := by
  decide +kernel
theorem c5198t_closed : every (GhostNGram.checkLocal c5198M c5198S 2) c5198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c5198tl c5198tr (by decide +kernel) c5198tl_closed c5198tr_closed
noncomputable def c5198 : VerifiedNonhalting4 := ⟨c5198M,
  GhostNGram.check_neverHalts c5198M c5198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5198t_closed)⟩
noncomputable def c5199M : Machine 4 := unpackMachine4 14913839497
noncomputable def c5199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdfff3cfc3ff00f1f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c5199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3ff0cc3f23fcbc323f37fcd33c8333
noncomputable def c5199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5199tl c5199tr
noncomputable def c5199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5199t⟩
theorem c5199tl_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199tl.values = true := by
  decide +kernel
theorem c5199tr_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199tr.values = true := by
  decide +kernel
theorem c5199t_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5199tl c5199tr (by decide +kernel) c5199tl_closed c5199tr_closed
noncomputable def c5199 : VerifiedNonhalting4 := ⟨c5199M,
  GhostNGram.check_neverHalts c5199M c5199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5199t_closed)⟩
noncomputable def c5200M : Machine 4 := unpackMachine4 15105839497
noncomputable def c5200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c7cfcfcf0cfc3ff3ff0f3c0ff003c0030f0c3f3033c3c3c
noncomputable def c5200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fffcfc3f3cfff33f0cc333ff37ccd0f34fcd0fcbcf3
noncomputable def c5200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5200tl c5200tr
noncomputable def c5200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5200t⟩
theorem c5200tl_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200tl.values = true := by
  decide +kernel
theorem c5200tr_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200tr.values = true := by
  decide +kernel
theorem c5200t_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5200tl c5200tr (by decide +kernel) c5200tl_closed c5200tr_closed
noncomputable def c5200 : VerifiedNonhalting4 := ⟨c5200M,
  GhostNGram.check_neverHalts c5200M c5200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5200t_closed)⟩
noncomputable def c5201M : Machine 4 := unpackMachine4 15169839497
noncomputable def c5201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcffc3cf03fc3f3000c3c3033c3c3c
noncomputable def c5201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cffff3f0fcf3ffccfc330ccffcd0f34fcd0fcbcf3
noncomputable def c5201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5201tl c5201tr
noncomputable def c5201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5201t⟩
theorem c5201tl_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201tl.values = true := by
  decide +kernel
theorem c5201tr_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201tr.values = true := by
  decide +kernel
theorem c5201t_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5201tl c5201tr (by decide +kernel) c5201tl_closed c5201tr_closed
noncomputable def c5201 : VerifiedNonhalting4 := ⟨c5201M,
  GhostNGram.check_neverHalts c5201M c5201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5201t_closed)⟩
noncomputable def c5202M : Machine 4 := unpackMachine4 14273855497
noncomputable def c5202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c5202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f233f7cfdc0cb3f2
noncomputable def c5202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5202tl c5202tr
noncomputable def c5202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5202t⟩
theorem c5202tl_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202tl.values = true := by
  decide +kernel
theorem c5202tr_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202tr.values = true := by
  decide +kernel
theorem c5202t_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5202tl c5202tr (by decide +kernel) c5202tl_closed c5202tr_closed
noncomputable def c5202 : VerifiedNonhalting4 := ⟨c5202M,
  GhostNGram.check_neverHalts c5202M c5202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5202t_closed)⟩
noncomputable def c5203M : Machine 4 := unpackMachine4 14913855497
noncomputable def c5203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c5203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5203t⟩
theorem c5203t_closed : every (GhostNGram.checkLocal c5203M c5203S 1) c5203t.values = true := by
  decide +kernel
noncomputable def c5203 : VerifiedNonhalting4 := ⟨c5203M,
  GhostNGram.check_neverHalts c5203M c5203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5203t_closed)⟩
noncomputable def c5204M : Machine 4 := unpackMachine4 14088263497
noncomputable def c5204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40f1c3c403df3f0c3100c3c3033f3c31
noncomputable def c5204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0ce333bcce3fcbff2f3f43f2cfc80ce
noncomputable def c5204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5204tl c5204tr
noncomputable def c5204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5204t⟩
theorem c5204tl_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204tl.values = true := by
  decide +kernel
theorem c5204tr_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204tr.values = true := by
  decide +kernel
theorem c5204t_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5204tl c5204tr (by decide +kernel) c5204tl_closed c5204tr_closed
noncomputable def c5204 : VerifiedNonhalting4 := ⟨c5204M,
  GhostNGram.check_neverHalts c5204M c5204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5204t_closed)⟩
noncomputable def c5205M : Machine 4 := unpackMachine4 14091463497
noncomputable def c5205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d33f3cfc00c0c30f0c3c31
noncomputable def c5205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ffff2c038cce0fcb3f233f7cfd00c8ff2
noncomputable def c5205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5205tl c5205tr
noncomputable def c5205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5205t⟩
theorem c5205tl_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205tl.values = true := by
  decide +kernel
theorem c5205tr_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205tr.values = true := by
  decide +kernel
theorem c5205t_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5205tl c5205tr (by decide +kernel) c5205tl_closed c5205tr_closed
noncomputable def c5205 : VerifiedNonhalting4 := ⟨c5205M,
  GhostNGram.check_neverHalts c5205M c5205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5205t_closed)⟩
noncomputable def c5206M : Machine 4 := unpackMachine4 14094663497
noncomputable def c5206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d33f3cfc00c0c30f0c3c31
noncomputable def c5206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef33b03fcfc8ff233f7cfd0fcbff2
noncomputable def c5206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5206tl c5206tr
noncomputable def c5206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5206t⟩
theorem c5206tl_closed : every (GhostNGram.checkLocal c5206M c5206S 1) c5206tl.values = true := by
  decide +kernel
theorem c5206tr_closed : every (GhostNGram.checkLocal c5206M c5206S 1) c5206tr.values = true := by
  decide +kernel
theorem c5206t_closed : every (GhostNGram.checkLocal c5206M c5206S 1) c5206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5206tl c5206tr (by decide +kernel) c5206tl_closed c5206tr_closed
noncomputable def c5206 : VerifiedNonhalting4 := ⟨c5206M,
  GhostNGram.check_neverHalts c5206M c5206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5206t_closed)⟩
noncomputable def c5207M : Machine 4 := unpackMachine4 14107463497
noncomputable def c5207tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c5207tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc4fc31ff0c4f3310f3f0f031fcfc3fff00c3f3f031
noncomputable def c5207tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c5207tlll c5207tllr
noncomputable def c5207tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc4f3f1fcfc4fff1fc3c4fcf1ffcc400f13c3c7fcf1
noncomputable def c5207tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0fcf7ff3d003f4333dfc0f43c3dff0f7f33d
noncomputable def c5207tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c5207tlrl c5207tlrr
noncomputable def c5207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c5207tll c5207tlr
noncomputable def c5207trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcbfffd000c80c323cff7f3fd033f4fcfdff3f4fffd
noncomputable def c5207trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bfc0e00c38330e030383c0e0c038f00efc038fc0e
noncomputable def c5207trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c5207trll c5207trlr
noncomputable def c5207trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33bf0ce0f338fcceffc3830ce03c383f0e3fc38f0ce
noncomputable def c5207trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3c0fcfc3f3ccfcffce3cf3bf3ce0ff3bffce
noncomputable def c5207trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c5207trrl c5207trrr
noncomputable def c5207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c5207trl c5207trr
noncomputable def c5207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c5207tl c5207tr
noncomputable def c5207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c5207t⟩
theorem c5207tlll_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tlll.values = true := by
  decide +kernel
theorem c5207tllr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tllr.values = true := by
  decide +kernel
theorem c5207tll_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c5207tlll c5207tllr (by decide +kernel) c5207tlll_closed c5207tllr_closed
theorem c5207tlrl_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tlrl.values = true := by
  decide +kernel
theorem c5207tlrr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tlrr.values = true := by
  decide +kernel
theorem c5207tlr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c5207tlrl c5207tlrr (by decide +kernel) c5207tlrl_closed c5207tlrr_closed
theorem c5207tl_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c5207tll c5207tlr (by decide +kernel) c5207tll_closed c5207tlr_closed
theorem c5207trll_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trll.values = true := by
  decide +kernel
theorem c5207trlr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trlr.values = true := by
  decide +kernel
theorem c5207trl_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c5207trll c5207trlr (by decide +kernel) c5207trll_closed c5207trlr_closed
theorem c5207trrl_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trrl.values = true := by
  decide +kernel
theorem c5207trrr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trrr.values = true := by
  decide +kernel
theorem c5207trr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c5207trrl c5207trrr (by decide +kernel) c5207trrl_closed c5207trrr_closed
theorem c5207tr_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c5207trl c5207trr (by decide +kernel) c5207trl_closed c5207trr_closed
theorem c5207t_closed : every (GhostNGram.checkLocal c5207M c5207S 2) c5207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c5207tl c5207tr (by decide +kernel) c5207tl_closed c5207tr_closed
noncomputable def c5207 : VerifiedNonhalting4 := ⟨c5207M,
  GhostNGram.check_neverHalts c5207M c5207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5207t_closed)⟩
noncomputable def c5208M : Machine 4 := unpackMachine4 14110663497
noncomputable def c5208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfdf3c0cfc00c3c3033c3c31
noncomputable def c5208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccce3ff7ffd0fcbcce
noncomputable def c5208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5208tl c5208tr
noncomputable def c5208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5208t⟩
theorem c5208tl_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tl.values = true := by
  decide +kernel
theorem c5208tr_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tr.values = true := by
  decide +kernel
theorem c5208t_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5208tl c5208tr (by decide +kernel) c5208tl_closed c5208tr_closed
noncomputable def c5208 : VerifiedNonhalting4 := ⟨c5208M,
  GhostNGram.check_neverHalts c5208M c5208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5208t_closed)⟩
noncomputable def c5209M : Machine 4 := unpackMachine4 14120263497
noncomputable def c5209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c5209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5209t⟩
theorem c5209t_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209t.values = true := by
  decide +kernel
noncomputable def c5209 : VerifiedNonhalting4 := ⟨c5209M,
  GhostNGram.check_neverHalts c5209M c5209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5209t_closed)⟩
noncomputable def c5210M : Machine 4 := unpackMachine4 14123463497
noncomputable def c5210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5210t⟩
theorem c5210t_closed : every (GhostNGram.checkLocal c5210M c5210S 1) c5210t.values = true := by
  decide +kernel
noncomputable def c5210 : VerifiedNonhalting4 := ⟨c5210M,
  GhostNGram.check_neverHalts c5210M c5210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5210t_closed)⟩
noncomputable def c5211M : Machine 4 := unpackMachine4 14126663497
noncomputable def c5211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c5211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5211t⟩
theorem c5211t_closed : every (GhostNGram.checkLocal c5211M c5211S 1) c5211t.values = true := by
  decide +kernel
noncomputable def c5211 : VerifiedNonhalting4 := ⟨c5211M,
  GhostNGram.check_neverHalts c5211M c5211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5211t_closed)⟩
noncomputable def c5212M : Machine 4 := unpackMachine4 14136263497
noncomputable def c5212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfefff43fd3ff43f233f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5212t⟩
theorem c5212t_closed : every (GhostNGram.checkLocal c5212M c5212S 1) c5212t.values = true := by
  decide +kernel
noncomputable def c5212 : VerifiedNonhalting4 := ⟨c5212M,
  GhostNGram.check_neverHalts c5212M c5212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5212t_closed)⟩
noncomputable def c5213M : Machine 4 := unpackMachine4 14142663497
noncomputable def c5213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe0fc8cfef0fccfd03c7c3df3f0030f0c0cfcf0c7cfd
noncomputable def c5213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5213t⟩
theorem c5213t_closed : every (GhostNGram.checkLocal c5213M c5213S 1) c5213t.values = true := by
  decide +kernel
noncomputable def c5213 : VerifiedNonhalting4 := ⟨c5213M,
  GhostNGram.check_neverHalts c5213M c5213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5213t_closed)⟩
noncomputable def c5214M : Machine 4 := unpackMachine4 14085071497
noncomputable def c5214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c70fc33f3c3000c303003f3cfc
noncomputable def c5214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff3ce3f3bfceffcbc0e0fcb3f23fc83ce
noncomputable def c5214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5214tl c5214tr
noncomputable def c5214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5214t⟩
theorem c5214tl_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214tl.values = true := by
  decide +kernel
theorem c5214tr_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214tr.values = true := by
  decide +kernel
theorem c5214t_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5214tl c5214tr (by decide +kernel) c5214tl_closed c5214tr_closed
noncomputable def c5214 : VerifiedNonhalting4 := ⟨c5214M,
  GhostNGram.check_neverHalts c5214M c5214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5214t_closed)⟩
noncomputable def c5215M : Machine 4 := unpackMachine4 14091471497
noncomputable def c5215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4cfc00c0c30f0c3cfc
noncomputable def c5215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c0ef03b3f2f3f70320fc8ff2
noncomputable def c5215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5215tl c5215tr
noncomputable def c5215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5215t⟩
theorem c5215tl_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215tl.values = true := by
  decide +kernel
theorem c5215tr_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215tr.values = true := by
  decide +kernel
theorem c5215t_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5215tl c5215tr (by decide +kernel) c5215tl_closed c5215tr_closed
noncomputable def c5215 : VerifiedNonhalting4 := ⟨c5215M,
  GhostNGram.check_neverHalts c5215M c5215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5215t_closed)⟩
noncomputable def c5216M : Machine 4 := unpackMachine4 14104271497
noncomputable def c5216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc3ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c5216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5216t⟩
theorem c5216t_closed : every (GhostNGram.checkLocal c5216M c5216S 1) c5216t.values = true := by
  decide +kernel
noncomputable def c5216 : VerifiedNonhalting4 := ⟨c5216M,
  GhostNGram.check_neverHalts c5216M c5216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5216t_closed)⟩
noncomputable def c5217M : Machine 4 := unpackMachine4 14107471497
noncomputable def c5217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc3f00380320fc8c0e33f40f103f7c3000c0c3033f3cfd
noncomputable def c5217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5217t⟩
theorem c5217t_closed : every (GhostNGram.checkLocal c5217M c5217S 1) c5217t.values = true := by
  decide +kernel
noncomputable def c5217 : VerifiedNonhalting4 := ⟨c5217M,
  GhostNGram.check_neverHalts c5217M c5217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5217t_closed)⟩
noncomputable def c5218M : Machine 4 := unpackMachine4 14110671497
noncomputable def c5218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f2f038c3f03c4cfd00c3c3033f3cfd
noncomputable def c5218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5218t⟩
theorem c5218t_closed : every (GhostNGram.checkLocal c5218M c5218S 1) c5218t.values = true := by
  decide +kernel
noncomputable def c5218 : VerifiedNonhalting4 := ⟨c5218M,
  GhostNGram.check_neverHalts c5218M c5218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5218t_closed)⟩
noncomputable def c5219M : Machine 4 := unpackMachine4 14117071497
noncomputable def c5219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f2f0f80f100c3c3033f0cfd
noncomputable def c5219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5219t⟩
theorem c5219t_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219t.values = true := by
  decide +kernel
noncomputable def c5219 : VerifiedNonhalting4 := ⟨c5219M,
  GhostNGram.check_neverHalts c5219M c5219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5219t_closed)⟩
noncomputable def c5220M : Machine 4 := unpackMachine4 14120271497
noncomputable def c5220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5220t⟩
theorem c5220t_closed : every (GhostNGram.checkLocal c5220M c5220S 1) c5220t.values = true := by
  decide +kernel
noncomputable def c5220 : VerifiedNonhalting4 := ⟨c5220M,
  GhostNGram.check_neverHalts c5220M c5220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5220t_closed)⟩
noncomputable def c5221M : Machine 4 := unpackMachine4 14123471497
noncomputable def c5221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fcbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5221t⟩
theorem c5221t_closed : every (GhostNGram.checkLocal c5221M c5221S 1) c5221t.values = true := by
  decide +kernel
noncomputable def c5221 : VerifiedNonhalting4 := ⟨c5221M,
  GhostNGram.check_neverHalts c5221M c5221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5221t_closed)⟩
noncomputable def c5222M : Machine 4 := unpackMachine4 14133071497
noncomputable def c5222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3ef3f00f100c3c3033f0cfd
noncomputable def c5222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5222t⟩
theorem c5222t_closed : every (GhostNGram.checkLocal c5222M c5222S 1) c5222t.values = true := by
  decide +kernel
noncomputable def c5222 : VerifiedNonhalting4 := ⟨c5222M,
  GhostNGram.check_neverHalts c5222M c5222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5222t_closed)⟩
noncomputable def c5223M : Machine 4 := unpackMachine4 14136271497
noncomputable def c5223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f2f0f80f100c3c3033f0cfd
noncomputable def c5223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5223t⟩
theorem c5223t_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223t.values = true := by
  decide +kernel
noncomputable def c5223 : VerifiedNonhalting4 := ⟨c5223M,
  GhostNGram.check_neverHalts c5223M c5223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5223t_closed)⟩
noncomputable def c5224M : Machine 4 := unpackMachine4 14139471497
noncomputable def c5224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5ba62daec3d6eddb6bb0003a62dacc000eddb6b30f5ba62daec000e000de50f5b8009ac400000000600ef58000180bd6e0000602f5b8009ac4
noncomputable def c5224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xddb6678efc800048ebd720001238000262d99e00000194e0800045b33820000000ca040778003cadadea000f3740006db3382
noncomputable def c5224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254435371756) c5224tll c5224tlr
noncomputable def c5224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7aa62ddde01eaddb7778f5bedbb6d6bd6fb6edb5807aa62ddde3d6f16edb5af5bc5bb6d63d6e04c5b5af5b81316d6000f16edb58003edbb6d6
noncomputable def c5224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadebb6eeedc07ac5bbbb7adeb16eeedc07aedbbbb7adea0002e9c07a8131bb701de002639ab7a80098e601de000163eb7a8131bb7
noncomputable def c5224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987878964702) c5224trl c5224trr
noncomputable def c5224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940775102) c5224tl c5224tr
noncomputable def c5224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdb7716ec098b76d4c5a00240018000), (unpackWindows 7 3 5 0x17adcf5bd6f501ea03bc0038000), c5224t⟩
theorem c5224tll_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224tll.values = true := by
  decide +kernel
theorem c5224tlr_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224tlr.values = true := by
  decide +kernel
theorem c5224tl_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254435371756) c5224tll c5224tlr (by decide +kernel) c5224tll_closed c5224tlr_closed
theorem c5224trl_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224trl.values = true := by
  decide +kernel
theorem c5224trr_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224trr.values = true := by
  decide +kernel
theorem c5224tr_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987878964702) c5224trl c5224trr (by decide +kernel) c5224trl_closed c5224trr_closed
theorem c5224t_closed : every (GhostNGram.checkLocal c5224M c5224S 2) c5224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940775102) c5224tl c5224tr (by decide +kernel) c5224tl_closed c5224tr_closed
noncomputable def c5224 : VerifiedNonhalting4 := ⟨c5224M,
  GhostNGram.check_neverHalts c5224M c5224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5224t_closed)⟩
noncomputable def c5225M : Machine 4 := unpackMachine4 14081879497
noncomputable def c5225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfd0fc80f100c3c3033f0cfd
noncomputable def c5225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5225t⟩
theorem c5225t_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225t.values = true := by
  decide +kernel
noncomputable def c5225 : VerifiedNonhalting4 := ⟨c5225M,
  GhostNGram.check_neverHalts c5225M c5225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5225t_closed)⟩
noncomputable def c5226M : Machine 4 := unpackMachine4 14209895497
noncomputable def c5226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcc0c4cfc00c3c30f0f03fc
noncomputable def c5226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc3f2f3f4cf2f3cbc03
noncomputable def c5226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5226tl c5226tr
noncomputable def c5226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5226t⟩
theorem c5226tl_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226tl.values = true := by
  decide +kernel
theorem c5226tr_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226tr.values = true := by
  decide +kernel
theorem c5226t_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5226tl c5226tr (by decide +kernel) c5226tl_closed c5226tr_closed
noncomputable def c5226 : VerifiedNonhalting4 := ⟨c5226M,
  GhostNGram.check_neverHalts c5226M c5226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5226t_closed)⟩
noncomputable def c5227M : Machine 4 := unpackMachine4 14273895497
noncomputable def c5227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfc0f030fc3c3f0f3f0000c33030fc0c3f3f0
noncomputable def c5227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7fffc003c43ffc3cff3f3fc03ff0fffc
noncomputable def c5227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c5227tll c5227tlr
noncomputable def c5227trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fc03f2fc00ffffdfc3f43ffd3fff7c032
noncomputable def c5227trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c5227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c5227trl c5227trr
noncomputable def c5227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c5227tl c5227tr
noncomputable def c5227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5227t⟩
theorem c5227tll_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227tll.values = true := by
  decide +kernel
theorem c5227tlr_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227tlr.values = true := by
  decide +kernel
theorem c5227tl_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c5227tll c5227tlr (by decide +kernel) c5227tll_closed c5227tlr_closed
theorem c5227trl_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227trl.values = true := by
  decide +kernel
theorem c5227trr_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227trr.values = true := by
  decide +kernel
theorem c5227tr_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c5227trl c5227trr (by decide +kernel) c5227trl_closed c5227trr_closed
theorem c5227t_closed : every (GhostNGram.checkLocal c5227M c5227S 2) c5227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c5227tl c5227tr (by decide +kernel) c5227tl_closed c5227tr_closed
noncomputable def c5227 : VerifiedNonhalting4 := ⟨c5227M,
  GhostNGram.check_neverHalts c5227M c5227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5227t_closed)⟩
noncomputable def c5228M : Machine 4 := unpackMachine4 14337895497
noncomputable def c5228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c5228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff003f00fc3f3fcbff2f3f43f2cfc8003
noncomputable def c5228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5228tl c5228tr
noncomputable def c5228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5228t⟩
theorem c5228tl_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tl.values = true := by
  decide +kernel
theorem c5228tr_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tr.values = true := by
  decide +kernel
theorem c5228t_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5228tl c5228tr (by decide +kernel) c5228tl_closed c5228tr_closed
noncomputable def c5228 : VerifiedNonhalting4 := ⟨c5228M,
  GhostNGram.check_neverHalts c5228M c5228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5228t_closed)⟩
noncomputable def c5229M : Machine 4 := unpackMachine4 14465895497
noncomputable def c5229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3f233f7cfdf00fffc0ff0ffcf0f0030f0c0c3c33f00f1
noncomputable def c5229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5229t⟩
theorem c5229t_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229t.values = true := by
  decide +kernel
noncomputable def c5229 : VerifiedNonhalting4 := ⟨c5229M,
  GhostNGram.check_neverHalts c5229M c5229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5229t_closed)⟩
noncomputable def c5230M : Machine 4 := unpackMachine4 14529895497
noncomputable def c5230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c5230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3f2f0f4cfdf3f7c03
noncomputable def c5230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c5230tl c5230tr
noncomputable def c5230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5230t⟩
theorem c5230tl_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tl.values = true := by
  decide +kernel
theorem c5230tr_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tr.values = true := by
  decide +kernel
theorem c5230t_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c5230tl c5230tr (by decide +kernel) c5230tl_closed c5230tr_closed
noncomputable def c5230 : VerifiedNonhalting4 := ⟨c5230M,
  GhostNGram.check_neverHalts c5230M c5230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5230t_closed)⟩
noncomputable def c5231M : Machine 4 := unpackMachine4 14657895497
noncomputable def c5231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc03f3f43f230fc0f13ff3ffc33f0030f0c3c3c0ff0cfd
noncomputable def c5231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5231t⟩
theorem c5231t_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231t.values = true := by
  decide +kernel
noncomputable def c5231 : VerifiedNonhalting4 := ⟨c5231M,
  GhostNGram.check_neverHalts c5231M c5231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5231t_closed)⟩
noncomputable def c5232M : Machine 4 := unpackMachine4 14785895497
noncomputable def c5232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c33fff03fc3ff3c3c00c3c3033f00f1
noncomputable def c5232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5232t⟩
theorem c5232t_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232t.values = true := by
  decide +kernel
noncomputable def c5232 : VerifiedNonhalting4 := ⟨c5232M,
  GhostNGram.check_neverHalts c5232M c5232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5232t_closed)⟩
noncomputable def c5233M : Machine 4 := unpackMachine4 14913895497
noncomputable def c5233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3f2f3f7c32f0cc0f13ff3ffc33f0030f0c3c3c0ff0cfd
noncomputable def c5233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5233t⟩
theorem c5233t_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233t.values = true := by
  decide +kernel
noncomputable def c5233 : VerifiedNonhalting4 := ⟨c5233M,
  GhostNGram.check_neverHalts c5233M c5233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5233t_closed)⟩
noncomputable def c5234M : Machine 4 := unpackMachine4 14977895497
noncomputable def c5234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c33fff03fc3ff3c3c00c3c3033f00f1
noncomputable def c5234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5234t⟩
theorem c5234t_closed : every (GhostNGram.checkLocal c5234M c5234S 1) c5234t.values = true := by
  decide +kernel
noncomputable def c5234 : VerifiedNonhalting4 := ⟨c5234M,
  GhostNGram.check_neverHalts c5234M c5234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5234t_closed)⟩
noncomputable def c5235M : Machine 4 := unpackMachine4 15105895497
noncomputable def c5235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc3f233f7cfdf0cfffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c5235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5235t⟩
theorem c5235t_closed : every (GhostNGram.checkLocal c5235M c5235S 1) c5235t.values = true := by
  decide +kernel
noncomputable def c5235 : VerifiedNonhalting4 := ⟨c5235M,
  GhostNGram.check_neverHalts c5235M c5235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5235t_closed)⟩
noncomputable def c5236M : Machine 4 := unpackMachine4 15169895497
noncomputable def c5236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c33fff03fc3ff3c3c00c3c3033f00f1
noncomputable def c5236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5236t⟩
theorem c5236t_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236t.values = true := by
  decide +kernel
noncomputable def c5236 : VerifiedNonhalting4 := ⟨c5236M,
  GhostNGram.check_neverHalts c5236M c5236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5236t_closed)⟩
noncomputable def c5237M : Machine 4 := unpackMachine4 15297895497
noncomputable def c5237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c33fff03fc3ff3c3c00c3c3033f00f1
noncomputable def c5237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5237t⟩
theorem c5237t_closed : every (GhostNGram.checkLocal c5237M c5237S 1) c5237t.values = true := by
  decide +kernel
noncomputable def c5237 : VerifiedNonhalting4 := ⟨c5237M,
  GhostNGram.check_neverHalts c5237M c5237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5237t_closed)⟩
noncomputable def c5238M : Machine 4 := unpackMachine4 14209903497
noncomputable def c5238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f7ffcc0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c5238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff33cbcf20ff4ffdfff43f2
noncomputable def c5238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5238tl c5238tr
noncomputable def c5238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5238t⟩
theorem c5238tl_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tl.values = true := by
  decide +kernel
theorem c5238tr_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tr.values = true := by
  decide +kernel
theorem c5238t_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5238tl c5238tr (by decide +kernel) c5238tl_closed c5238tr_closed
noncomputable def c5238 : VerifiedNonhalting4 := ⟨c5238M,
  GhostNGram.check_neverHalts c5238M c5238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5238t_closed)⟩
noncomputable def c5239M : Machine 4 := unpackMachine4 14337903497
noncomputable def c5239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e2000f2d40000003281000197dca040000f2fb9d000e000e250003e5f789400000000600f168000180acea0001630f1a80799bc
noncomputable def c5239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23598003ae79d56000100c078800068f01e23cbeb7d684000040300000194e080003ee53824210000100eab40000403
noncomputable def c5239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940021701) c5239tl c5239tr
noncomputable def c5239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x79cbee3cbc0018000), (unpackWindows 10 3 5 0x2b3a9e358d6603c6755d5685a1084200038000), c5239t⟩
theorem c5239tl_closed : every (GhostNGram.checkLocal c5239M c5239S 2) c5239tl.values = true := by
  decide +kernel
theorem c5239tr_closed : every (GhostNGram.checkLocal c5239M c5239S 2) c5239tr.values = true := by
  decide +kernel
theorem c5239t_closed : every (GhostNGram.checkLocal c5239M c5239S 2) c5239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940021701) c5239tl c5239tr (by decide +kernel) c5239tl_closed c5239tr_closed
noncomputable def c5239 : VerifiedNonhalting4 := ⟨c5239M,
  GhostNGram.check_neverHalts c5239M c5239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5239t_closed)⟩
noncomputable def c5240M : Machine 4 := unpackMachine4 14465903497
noncomputable def c5240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c5240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3ffffdf3f43fd3ff43f2
noncomputable def c5240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5240tl c5240tr
noncomputable def c5240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5240t⟩
theorem c5240tl_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tl.values = true := by
  decide +kernel
theorem c5240tr_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tr.values = true := by
  decide +kernel
theorem c5240t_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5240tl c5240tr (by decide +kernel) c5240tl_closed c5240tr_closed
noncomputable def c5240 : VerifiedNonhalting4 := ⟨c5240M,
  GhostNGram.check_neverHalts c5240M c5240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5240t_closed)⟩
noncomputable def c5241M : Machine 4 := unpackMachine4 14529903497
noncomputable def c5241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff3ff7ffd33f7cfd0ff43f2
noncomputable def c5241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5241tl c5241tr
noncomputable def c5241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5241t⟩
theorem c5241tl_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tl.values = true := by
  decide +kernel
theorem c5241tr_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tr.values = true := by
  decide +kernel
theorem c5241t_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5241tl c5241tr (by decide +kernel) c5241tl_closed c5241tr_closed
noncomputable def c5241 : VerifiedNonhalting4 := ⟨c5241M,
  GhostNGram.check_neverHalts c5241M c5241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5241t_closed)⟩
noncomputable def c5242M : Machine 4 := unpackMachine4 14657903497
noncomputable def c5242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fc3f20ff4ffdfff7c03
noncomputable def c5242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5242tl c5242tr
noncomputable def c5242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5242t⟩
theorem c5242tl_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242tl.values = true := by
  decide +kernel
theorem c5242tr_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242tr.values = true := by
  decide +kernel
theorem c5242t_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5242tl c5242tr (by decide +kernel) c5242tl_closed c5242tr_closed
noncomputable def c5242 : VerifiedNonhalting4 := ⟨c5242M,
  GhostNGram.check_neverHalts c5242M c5242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5242t_closed)⟩
noncomputable def c5243M : Machine 4 := unpackMachine4 14785903497
noncomputable def c5243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffffdf3f43fd3ff43f2
noncomputable def c5243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5243tl c5243tr
noncomputable def c5243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5243t⟩
theorem c5243tl_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tl.values = true := by
  decide +kernel
theorem c5243tr_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tr.values = true := by
  decide +kernel
theorem c5243t_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5243tl c5243tr (by decide +kernel) c5243tl_closed c5243tr_closed
noncomputable def c5243 : VerifiedNonhalting4 := ⟨c5243M,
  GhostNGram.check_neverHalts c5243M c5243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5243t_closed)⟩
noncomputable def c5244M : Machine 4 := unpackMachine4 14913903497
noncomputable def c5244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffc320ff4ffdfff43f2
noncomputable def c5244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5244tl c5244tr
noncomputable def c5244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5244t⟩
theorem c5244tl_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244tl.values = true := by
  decide +kernel
theorem c5244tr_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244tr.values = true := by
  decide +kernel
theorem c5244t_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5244tl c5244tr (by decide +kernel) c5244tl_closed c5244tr_closed
noncomputable def c5244 : VerifiedNonhalting4 := ⟨c5244M,
  GhostNGram.check_neverHalts c5244M c5244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5244t_closed)⟩
noncomputable def c5245M : Machine 4 := unpackMachine4 14977903497
noncomputable def c5245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffffdf3f43fd3ff43f2
noncomputable def c5245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5245tl c5245tr
noncomputable def c5245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5245t⟩
theorem c5245tl_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245tl.values = true := by
  decide +kernel
theorem c5245tr_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245tr.values = true := by
  decide +kernel
theorem c5245t_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5245tl c5245tr (by decide +kernel) c5245tl_closed c5245tr_closed
noncomputable def c5245 : VerifiedNonhalting4 := ⟨c5245M,
  GhostNGram.check_neverHalts c5245M c5245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5245t_closed)⟩
noncomputable def c5246M : Machine 4 := unpackMachine4 15105903497
noncomputable def c5246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffffdf3f43fd3ff43f2
noncomputable def c5246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5246tl c5246tr
noncomputable def c5246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5246t⟩
theorem c5246tl_closed : every (GhostNGram.checkLocal c5246M c5246S 1) c5246tl.values = true := by
  decide +kernel
theorem c5246tr_closed : every (GhostNGram.checkLocal c5246M c5246S 1) c5246tr.values = true := by
  decide +kernel
theorem c5246t_closed : every (GhostNGram.checkLocal c5246M c5246S 1) c5246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5246tl c5246tr (by decide +kernel) c5246tl_closed c5246tr_closed
noncomputable def c5246 : VerifiedNonhalting4 := ⟨c5246M,
  GhostNGram.check_neverHalts c5246M c5246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5246t_closed)⟩
noncomputable def c5247M : Machine 4 := unpackMachine4 15169903497
noncomputable def c5247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffffdf3f43fd3ff43f2
noncomputable def c5247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5247tl c5247tr
noncomputable def c5247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5247t⟩
theorem c5247tl_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247tl.values = true := by
  decide +kernel
theorem c5247tr_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247tr.values = true := by
  decide +kernel
theorem c5247t_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5247tl c5247tr (by decide +kernel) c5247tl_closed c5247tr_closed
noncomputable def c5247 : VerifiedNonhalting4 := ⟨c5247M,
  GhostNGram.check_neverHalts c5247M c5247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5247t_closed)⟩
noncomputable def c5248M : Machine 4 := unpackMachine4 15297903497
noncomputable def c5248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c5248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3fc3f20ff4ffdfff7c33
noncomputable def c5248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5248tl c5248tr
noncomputable def c5248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5248t⟩
theorem c5248tl_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tl.values = true := by
  decide +kernel
theorem c5248tr_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tr.values = true := by
  decide +kernel
theorem c5248t_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5248tl c5248tr (by decide +kernel) c5248tl_closed c5248tr_closed
noncomputable def c5248 : VerifiedNonhalting4 := ⟨c5248M,
  GhostNGram.check_neverHalts c5248M c5248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5248t_closed)⟩
noncomputable def c5249M : Machine 4 := unpackMachine4 14085111497
noncomputable def c5249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc3f0cfc00c3c3003f3cfc
noncomputable def c5249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f3bfce30fc3cecfc8ff2ffcb3ce
noncomputable def c5249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5249tl c5249tr
noncomputable def c5249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5249t⟩
theorem c5249tl_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tl.values = true := by
  decide +kernel
theorem c5249tr_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tr.values = true := by
  decide +kernel
theorem c5249t_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5249tl c5249tr (by decide +kernel) c5249tl_closed c5249tr_closed
noncomputable def c5249 : VerifiedNonhalting4 := ⟨c5249M,
  GhostNGram.check_neverHalts c5249M c5249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5249t_closed)⟩
noncomputable def c5250M : Machine 4 := unpackMachine4 14088311497
noncomputable def c5250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcfceff3bff20fc8ff20f38cfd03f70fdf3f0030f0c0cfc03c7cfd
noncomputable def c5250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5250t⟩
theorem c5250t_closed : every (GhostNGram.checkLocal c5250M c5250S 1) c5250t.values = true := by
  decide +kernel
noncomputable def c5250 : VerifiedNonhalting4 := ⟨c5250M,
  GhostNGram.check_neverHalts c5250M c5250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5250t_closed)⟩
noncomputable def c5251M : Machine 4 := unpackMachine4 14091511497
noncomputable def c5251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c5251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c5251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5251tl c5251tr
noncomputable def c5251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5251t⟩
theorem c5251tl_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tl.values = true := by
  decide +kernel
theorem c5251tr_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251tr.values = true := by
  decide +kernel
theorem c5251t_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5251tl c5251tr (by decide +kernel) c5251tl_closed c5251tr_closed
noncomputable def c5251 : VerifiedNonhalting4 := ⟨c5251M,
  GhostNGram.check_neverHalts c5251M c5251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5251t_closed)⟩
noncomputable def c5252M : Machine 4 := unpackMachine4 14107511497
noncomputable def c5252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0c3f03cfc003c7f3f0000c3f0300fcc3fff0
noncomputable def c5252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3fce3c0fc0f0e3fff40c3200fc833ce
noncomputable def c5252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c5252tl c5252tr
noncomputable def c5252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5252t⟩
theorem c5252tl_closed : every (GhostNGram.checkLocal c5252M c5252S 2) c5252tl.values = true := by
  decide +kernel
theorem c5252tr_closed : every (GhostNGram.checkLocal c5252M c5252S 2) c5252tr.values = true := by
  decide +kernel
theorem c5252t_closed : every (GhostNGram.checkLocal c5252M c5252S 2) c5252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c5252tl c5252tr (by decide +kernel) c5252tl_closed c5252tr_closed
noncomputable def c5252 : VerifiedNonhalting4 := ⟨c5252M,
  GhostNGram.check_neverHalts c5252M c5252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5252t_closed)⟩
noncomputable def c5253M : Machine 4 := unpackMachine4 14110711497
noncomputable def c5253tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12fbd6759a83bd2000df512fb80759a8002359d66a0efbd6759a8000e000da5000880759a800000000600ed480001804bd20000600efb80759a8
noncomputable def c5253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeb3ac500013aceb14000000328101da000ea95e978003aa5000f3acdf50ef4ceb37d4000e3acdf50ef48eb37d44bd23acdf512f4ceb37d4
noncomputable def c5253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583064532) c5253tll c5253tlr
noncomputable def c5253trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef4d67553e4bd359d54f8ef4807553e4bd201d54f8003d67553e00000194e0800056753827a5e3aceb74077ceb3add7a5f3aceb740038075536
noncomputable def c5253trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77d6754cf7a5f59d533de97ceaaba701de01d533de9780754cf01de3aaae9de978eaaba77a5e000123c0000eaa89f00013aaa27c077ceaaba7
noncomputable def c5253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602703) c5253trl c5253trr
noncomputable def c5253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093453021) c5253tl c5253tr
noncomputable def c5253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a80759d663acc0018000), (unpackWindows 7 3 5 0xf4bc07780ed4bd277a40038000), c5253t⟩
theorem c5253tll_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tll.values = true := by
  decide +kernel
theorem c5253tlr_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tlr.values = true := by
  decide +kernel
theorem c5253tl_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583064532) c5253tll c5253tlr (by decide +kernel) c5253tll_closed c5253tlr_closed
theorem c5253trl_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253trl.values = true := by
  decide +kernel
theorem c5253trr_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253trr.values = true := by
  decide +kernel
theorem c5253tr_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602703) c5253trl c5253trr (by decide +kernel) c5253trl_closed c5253trr_closed
theorem c5253t_closed : every (GhostNGram.checkLocal c5253M c5253S 2) c5253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093453021) c5253tl c5253tr (by decide +kernel) c5253tl_closed c5253tr_closed
noncomputable def c5253 : VerifiedNonhalting4 := ⟨c5253M,
  GhostNGram.check_neverHalts c5253M c5253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5253t_closed)⟩
noncomputable def c5254M : Machine 4 := unpackMachine4 14117111497
noncomputable def c5254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3f0fc83fe3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c5254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5254t⟩
theorem c5254t_closed : every (GhostNGram.checkLocal c5254M c5254S 1) c5254t.values = true := by
  decide +kernel
noncomputable def c5254 : VerifiedNonhalting4 := ⟨c5254M,
  GhostNGram.check_neverHalts c5254M c5254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5254t_closed)⟩
noncomputable def c5255M : Machine 4 := unpackMachine4 14120311497
noncomputable def c5255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3f20ff8ffe03c4cfd00c3c3033f3cfd
noncomputable def c5255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5255t⟩
theorem c5255t_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255t.values = true := by
  decide +kernel
noncomputable def c5255 : VerifiedNonhalting4 := ⟨c5255M,
  GhostNGram.check_neverHalts c5255M c5255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5255t_closed)⟩
noncomputable def c5256M : Machine 4 := unpackMachine4 14123511497
noncomputable def c5256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef3fbc3e33f83fef0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c5256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5256t⟩
theorem c5256t_closed : every (GhostNGram.checkLocal c5256M c5256S 1) c5256t.values = true := by
  decide +kernel
noncomputable def c5256 : VerifiedNonhalting4 := ⟨c5256M,
  GhostNGram.check_neverHalts c5256M c5256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5256t_closed)⟩
noncomputable def c5257M : Machine 4 := unpackMachine4 14133111497
noncomputable def c5257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ffc3fff3fffc3c3f3f0fc000c3f0300c3f00ffc
noncomputable def c5257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff03f0cffcf3ff3cffbf3fefc3f403f20cff8f03f
noncomputable def c5257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c5257tl c5257tr
noncomputable def c5257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5257t⟩
theorem c5257tl_closed : every (GhostNGram.checkLocal c5257M c5257S 2) c5257tl.values = true := by
  decide +kernel
theorem c5257tr_closed : every (GhostNGram.checkLocal c5257M c5257S 2) c5257tr.values = true := by
  decide +kernel
theorem c5257t_closed : every (GhostNGram.checkLocal c5257M c5257S 2) c5257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c5257tl c5257tr (by decide +kernel) c5257tl_closed c5257tr_closed
noncomputable def c5257 : VerifiedNonhalting4 := ⟨c5257M,
  GhostNGram.check_neverHalts c5257M c5257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5257t_closed)⟩
noncomputable def c5258M : Machine 4 := unpackMachine4 14136311497
noncomputable def c5258tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be6000df50003aeab7c43be6000df50003800369400000000600ed480001809bd200006000038eab7c4
noncomputable def c5258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cde000ea940002eab89d01da000ea9400000032819be63aadf50ef9aeab7d49be6baadf500000eab89d
noncomputable def c5258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029062703060) c5258tll c5258tlr
noncomputable def c5258trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9be601d56f800380755b63be601d56f800000653827cde3aaeb34077aeabacd7cdebaaeb340005571382
noncomputable def c5258trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cdf55d66bdf3780759af01df55d66bdf37800048f3be755d56fa6f9d5755be01da000123c07780759af
noncomputable def c5258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029133758) c5258trl c5258trr
noncomputable def c5258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093420237) c5258tl c5258tr
noncomputable def c5258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x137ccef9be6f01de03b40038000), c5258t⟩
theorem c5258tll_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258tll.values = true := by
  decide +kernel
theorem c5258tlr_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258tlr.values = true := by
  decide +kernel
theorem c5258tl_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029062703060) c5258tll c5258tlr (by decide +kernel) c5258tll_closed c5258tlr_closed
theorem c5258trl_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258trl.values = true := by
  decide +kernel
theorem c5258trr_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258trr.values = true := by
  decide +kernel
theorem c5258tr_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029133758) c5258trl c5258trr (by decide +kernel) c5258trl_closed c5258trr_closed
theorem c5258t_closed : every (GhostNGram.checkLocal c5258M c5258S 2) c5258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093420237) c5258tl c5258tr (by decide +kernel) c5258tl_closed c5258tr_closed
noncomputable def c5258 : VerifiedNonhalting4 := ⟨c5258M,
  GhostNGram.check_neverHalts c5258M c5258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5258t_closed)⟩
noncomputable def c5259M : Machine 4 := unpackMachine4 14139511497
noncomputable def c5259tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xacea3bae790f3a80037dcacea000df70f3a8eeb9e4000e000da500038eeb9c400000000600ed48000180abd20000600003af2b9c4
noncomputable def c5259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f2b89e000175c4e08000657138200003bae27a7578003ba5aceabcae790000000328101da000ee940000065382
noncomputable def c5259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046545086948) c5259tll c5259tlr
noncomputable def c5259trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d663baf358f3ae5795ceaceb95e57380798eebcd63ceb75e573ab3add795ce3cea01dd6fab3a80775be000f75e5738003e5795ce
noncomputable def c5259trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759e579aaf01e775e6abe759dd79aaf01e795e6abc0798077aaf9d66bcaf358076800048f9d5e000123e7598077aaf
noncomputable def c5259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32664370390) c5259trl c5259trr
noncomputable def c5259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940012982) c5259tl c5259tr
noncomputable def c5259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e6ebc80775e563bac0018000), (unpackWindows 8 3 5 0xacea79d675980f39d5e03b40038000), c5259t⟩
theorem c5259tll_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259tll.values = true := by
  decide +kernel
theorem c5259tlr_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259tlr.values = true := by
  decide +kernel
theorem c5259tl_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046545086948) c5259tll c5259tlr (by decide +kernel) c5259tll_closed c5259tlr_closed
theorem c5259trl_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259trl.values = true := by
  decide +kernel
theorem c5259trr_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259trr.values = true := by
  decide +kernel
theorem c5259tr_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32664370390) c5259trl c5259trr (by decide +kernel) c5259trl_closed c5259trr_closed
theorem c5259t_closed : every (GhostNGram.checkLocal c5259M c5259S 2) c5259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940012982) c5259tl c5259tr (by decide +kernel) c5259tl_closed c5259tr_closed
noncomputable def c5259 : VerifiedNonhalting4 := ⟨c5259M,
  GhostNGram.check_neverHalts c5259M c5259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5259t_closed)⟩
noncomputable def c5260M : Machine 4 := unpackMachine4 14081919497
noncomputable def c5260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcbc3f0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c5260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5260t⟩
theorem c5260t_closed : every (GhostNGram.checkLocal c5260M c5260S 1) c5260t.values = true := by
  decide +kernel
noncomputable def c5260 : VerifiedNonhalting4 := ⟨c5260M,
  GhostNGram.check_neverHalts c5260M c5260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5260t_closed)⟩
noncomputable def c5261M : Machine 4 := unpackMachine4 15428967497
noncomputable def c5261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c70fc33f303c00c303003f3cfc
noncomputable def c5261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300fcce0f3bff2cfc8ff2333b3ce
noncomputable def c5261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5261tl c5261tr
noncomputable def c5261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5261t⟩
theorem c5261tl_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tl.values = true := by
  decide +kernel
theorem c5261tr_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tr.values = true := by
  decide +kernel
theorem c5261t_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5261tl c5261tr (by decide +kernel) c5261tl_closed c5261tr_closed
noncomputable def c5261 : VerifiedNonhalting4 := ⟨c5261M,
  GhostNGram.check_neverHalts c5261M c5261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5261t_closed)⟩
noncomputable def c5262M : Machine 4 := unpackMachine4 15492967497
noncomputable def c5262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3103c70f133f3cfc00c303cf0f3031
noncomputable def c5262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff338c03f00fff20fcb3f23fc8cce
noncomputable def c5262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5262tl c5262tr
noncomputable def c5262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5262t⟩
theorem c5262tl_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tl.values = true := by
  decide +kernel
theorem c5262tr_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tr.values = true := by
  decide +kernel
theorem c5262t_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5262tl c5262tr (by decide +kernel) c5262tl_closed c5262tr_closed
noncomputable def c5262 : VerifiedNonhalting4 := ⟨c5262M,
  GhostNGram.check_neverHalts c5262M c5262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5262t_closed)⟩
noncomputable def c5263M : Machine 4 := unpackMachine4 15620967497
noncomputable def c5263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c7cfc00c303c33f3c31
noncomputable def c5263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003300fcce3fcbff23338003
noncomputable def c5263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5263tl c5263tr
noncomputable def c5263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5263t⟩
theorem c5263tl_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263tl.values = true := by
  decide +kernel
theorem c5263tr_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263tr.values = true := by
  decide +kernel
theorem c5263t_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5263tl c5263tr (by decide +kernel) c5263tl_closed c5263tr_closed
noncomputable def c5263 : VerifiedNonhalting4 := ⟨c5263M,
  GhostNGram.check_neverHalts c5263M c5263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5263t_closed)⟩
noncomputable def c5264M : Machine 4 := unpackMachine4 15748967497
noncomputable def c5264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcce300fff2cfc8ff2333b0f1f0c40f133f003000f303cf3f03f2
noncomputable def c5264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5264t⟩
theorem c5264t_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264t.values = true := by
  decide +kernel
noncomputable def c5264 : VerifiedNonhalting4 := ⟨c5264M,
  GhostNGram.check_neverHalts c5264M c5264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5264t_closed)⟩
noncomputable def c5265M : Machine 4 := unpackMachine4 15876967497
noncomputable def c5265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c7cfc00c303c33f3c31
noncomputable def c5265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce300f00e3fcbff20038cce
noncomputable def c5265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5265tl c5265tr
noncomputable def c5265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5265t⟩
theorem c5265tl_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tl.values = true := by
  decide +kernel
theorem c5265tr_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tr.values = true := by
  decide +kernel
theorem c5265t_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5265tl c5265tr (by decide +kernel) c5265tl_closed c5265tr_closed
noncomputable def c5265 : VerifiedNonhalting4 := ⟨c5265M,
  GhostNGram.check_neverHalts c5265M c5265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5265t_closed)⟩
noncomputable def c5266M : Machine 4 := unpackMachine4 15940967497
noncomputable def c5266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f133f3cfc00c003cc0f0c31
noncomputable def c5266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc0300ff03fc338cce3fcbff2033bcce
noncomputable def c5266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5266tl c5266tr
noncomputable def c5266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5266t⟩
theorem c5266tl_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tl.values = true := by
  decide +kernel
theorem c5266tr_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tr.values = true := by
  decide +kernel
theorem c5266t_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5266tl c5266tr (by decide +kernel) c5266tl_closed c5266tr_closed
noncomputable def c5266 : VerifiedNonhalting4 := ⟨c5266M,
  GhostNGram.check_neverHalts c5266M c5266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5266t_closed)⟩
noncomputable def c5267M : Machine 4 := unpackMachine4 16132967497
noncomputable def c5267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff338c33ffcb3f23fc8ccec3c7c3103c4cfc00c303cf3f03f2
noncomputable def c5267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5267t⟩
theorem c5267t_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267t.values = true := by
  decide +kernel
noncomputable def c5267 : VerifiedNonhalting4 := ⟨c5267M,
  GhostNGram.check_neverHalts c5267M c5267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5267t_closed)⟩
noncomputable def c5268M : Machine 4 := unpackMachine4 16260967497
noncomputable def c5268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cccce3fcbff2f3383f203c70f1f3f0030c0f0cfcf0c73f2
noncomputable def c5268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5268t⟩
theorem c5268t_closed : every (GhostNGram.checkLocal c5268M c5268S 1) c5268t.values = true := by
  decide +kernel
noncomputable def c5268 : VerifiedNonhalting4 := ⟨c5268M,
  GhostNGram.check_neverHalts c5268M c5268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5268t_closed)⟩
noncomputable def c5269M : Machine 4 := unpackMachine4 16388967497
noncomputable def c5269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f3c3103c70fc00c303c03f0cfc
noncomputable def c5269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330fcccecfc8ff2ffcbcce
noncomputable def c5269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5269tl c5269tr
noncomputable def c5269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5269t⟩
theorem c5269tl_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269tl.values = true := by
  decide +kernel
theorem c5269tr_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269tr.values = true := by
  decide +kernel
theorem c5269t_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5269tl c5269tr (by decide +kernel) c5269tl_closed c5269tr_closed
noncomputable def c5269 : VerifiedNonhalting4 := ⟨c5269M,
  GhostNGram.check_neverHalts c5269M c5269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5269t_closed)⟩
noncomputable def c5270M : Machine 4 := unpackMachine4 16516967497
noncomputable def c5270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c40f1c3c4cfc00c003cc0f3cfc
noncomputable def c5270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce30cf0ce3fcbff20338cce
noncomputable def c5270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5270tl c5270tr
noncomputable def c5270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5270t⟩
theorem c5270tl_closed : every (GhostNGram.checkLocal c5270M c5270S 1) c5270tl.values = true := by
  decide +kernel
theorem c5270tr_closed : every (GhostNGram.checkLocal c5270M c5270S 1) c5270tr.values = true := by
  decide +kernel
theorem c5270t_closed : every (GhostNGram.checkLocal c5270M c5270S 1) c5270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5270tl c5270tr (by decide +kernel) c5270tl_closed c5270tr_closed
noncomputable def c5270 : VerifiedNonhalting4 := ⟨c5270M,
  GhostNGram.check_neverHalts c5270M c5270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5270t_closed)⟩
noncomputable def c5271M : Machine 4 := unpackMachine4 15368175497
noncomputable def c5271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc3fffcb3f23fc8ccec0340f1c3c7cfc00c0cfcf0c43f2
noncomputable def c5271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5271t⟩
theorem c5271t_closed : every (GhostNGram.checkLocal c5271M c5271S 1) c5271t.values = true := by
  decide +kernel
noncomputable def c5271 : VerifiedNonhalting4 := ⟨c5271M,
  GhostNGram.check_neverHalts c5271M c5271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5271t_closed)⟩
noncomputable def c5272M : Machine 4 := unpackMachine4 15368231497
noncomputable def c5272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1c034ccdf3f3c3100c3c3033f00f1
noncomputable def c5272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0e333bcceffc830ef0c83f23fc8f0e
noncomputable def c5272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5272tl c5272tr
noncomputable def c5272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5272t⟩
theorem c5272tl_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272tl.values = true := by
  decide +kernel
theorem c5272tr_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272tr.values = true := by
  decide +kernel
theorem c5272t_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5272tl c5272tr (by decide +kernel) c5272tl_closed c5272tr_closed
noncomputable def c5272 : VerifiedNonhalting4 := ⟨c5272M,
  GhostNGram.check_neverHalts c5272M c5272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5272t_closed)⟩
noncomputable def c5273M : Machine 4 := unpackMachine4 15368263497
noncomputable def c5273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0cfcf3f3c31
noncomputable def c5273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380cecfc8ff2ffcb0ce
noncomputable def c5273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5273tl c5273tr
noncomputable def c5273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5273t⟩
theorem c5273tl_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273tl.values = true := by
  decide +kernel
theorem c5273tr_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273tr.values = true := by
  decide +kernel
theorem c5273t_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5273tl c5273tr (by decide +kernel) c5273tl_closed c5273tr_closed
noncomputable def c5273 : VerifiedNonhalting4 := ⟨c5273M,
  GhostNGram.check_neverHalts c5273M c5273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5273t_closed)⟩
noncomputable def c5274M : Machine 4 := unpackMachine4 15368295497
noncomputable def c5274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1c0f7c313ff3ffc03c4cfcf3f3cf000c0cf00fc03fc
noncomputable def c5274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f23338ffdf3f43fdfff7cce
noncomputable def c5274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c5274tl c5274tr
noncomputable def c5274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5274t⟩
theorem c5274tl_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274tl.values = true := by
  decide +kernel
theorem c5274tr_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274tr.values = true := by
  decide +kernel
theorem c5274t_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c5274tl c5274tr (by decide +kernel) c5274tl_closed c5274tr_closed
noncomputable def c5274 : VerifiedNonhalting4 := ⟨c5274M,
  GhostNGram.check_neverHalts c5274M c5274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5274t_closed)⟩
noncomputable def c5275M : Machine 4 := unpackMachine4 15368303497
noncomputable def c5275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdc0f4ff1ffc7c3df3c40f133c4ffc00c0cfcf0c43f1
noncomputable def c5275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffffff383ce3f3bc3f333bffd0fcb3fdf3f43fd3ff7cce
noncomputable def c5275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5275tl c5275tr
noncomputable def c5275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5275t⟩
theorem c5275tl_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tl.values = true := by
  decide +kernel
theorem c5275tr_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tr.values = true := by
  decide +kernel
theorem c5275t_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5275tl c5275tr (by decide +kernel) c5275tl_closed c5275tr_closed
noncomputable def c5275 : VerifiedNonhalting4 := ⟨c5275M,
  GhostNGram.check_neverHalts c5275M c5275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5275t_closed)⟩
noncomputable def c5276M : Machine 4 := unpackMachine4 15371391497
noncomputable def c5276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10337cfc00c0c3033f3c31
noncomputable def c5276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038ccef33bff20fcb3f23fc800e
noncomputable def c5276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5276tl c5276tr
noncomputable def c5276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5276t⟩
theorem c5276tl_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276tl.values = true := by
  decide +kernel
theorem c5276tr_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276tr.values = true := by
  decide +kernel
theorem c5276t_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5276tl c5276tr (by decide +kernel) c5276tl_closed c5276tr_closed
noncomputable def c5276 : VerifiedNonhalting4 := ⟨c5276M,
  GhostNGram.check_neverHalts c5276M c5276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5276t_closed)⟩
noncomputable def c5277M : Machine 4 := unpackMachine4 15371399497
noncomputable def c5277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00c80f1c3c40cdf3f0c3100c0c3033f3c31
noncomputable def c5277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0ff0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c5277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5277tl c5277tr
noncomputable def c5277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5277t⟩
theorem c5277tl_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tl.values = true := by
  decide +kernel
theorem c5277tr_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tr.values = true := by
  decide +kernel
theorem c5277t_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5277tl c5277tr (by decide +kernel) c5277tl_closed c5277tr_closed
noncomputable def c5277 : VerifiedNonhalting4 := ⟨c5277M,
  GhostNGram.check_neverHalts c5277M c5277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5277t_closed)⟩
noncomputable def c5278M : Machine 4 := unpackMachine4 15371431497
noncomputable def c5278tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba7601d6b80f1d8075ae0ba76000eb813cd8003ae08f36000eb82eeb80034d43bae01d53513cb8000180000000006039238000180000e000e252eeb80754d4
noncomputable def c5278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d748eb5c6d01e23ad71b5d748075c6dba7801d71b4f1e0075c6d4f24000f0763c90003c1d3c5a0000a040000003281ba5a0001436e9e0003c5d
noncomputable def c5278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3201495466625) c5278tll c5278tlr
noncomputable def c5278trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e200178d9d74800ae36bbaf5ae1c9ae9e0000baa75d200178d8eeb8eb8726bbae3ae1c9ae9e00009168f240000e0800000653823c780002458eebd6b8726
noncomputable def c5278trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78800068f75d2000db5dd748eb8df201e23ae37c9d74800068f01dc3ad6f89d770eb5be2ba7801e3728f1e0078dca75dc01d6f89d748078df2
noncomputable def c5278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030457158) c5278trl c5278trr
noncomputable def c5278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1359625585538) c5278tl c5278tr
noncomputable def c5278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d6a01d40018000), (unpackWindows 12 3 5 0x3c7974f2eeb9dd78f249e48078baee01dceba40038000), c5278t⟩
theorem c5278tll_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278tll.values = true := by
  decide +kernel
theorem c5278tlr_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278tlr.values = true := by
  decide +kernel
theorem c5278tl_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3201495466625) c5278tll c5278tlr (by decide +kernel) c5278tll_closed c5278tlr_closed
theorem c5278trl_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278trl.values = true := by
  decide +kernel
theorem c5278trr_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278trr.values = true := by
  decide +kernel
theorem c5278tr_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030457158) c5278trl c5278trr (by decide +kernel) c5278trl_closed c5278trr_closed
theorem c5278t_closed : every (GhostNGram.checkLocal c5278M c5278S 2) c5278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1359625585538) c5278tl c5278tr (by decide +kernel) c5278tl_closed c5278tr_closed
noncomputable def c5278 : VerifiedNonhalting4 := ⟨c5278M,
  GhostNGram.check_neverHalts c5278M c5278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5278t_closed)⟩
noncomputable def c5279M : Machine 4 := unpackMachine4 15371463497
noncomputable def c5279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7cfc00c0c3033f3c31
noncomputable def c5279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038ccef338ff200c83f2cfcbff2
noncomputable def c5279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5279tl c5279tr
noncomputable def c5279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5279t⟩
theorem c5279tl_closed : every (GhostNGram.checkLocal c5279M c5279S 1) c5279tl.values = true := by
  decide +kernel
theorem c5279tr_closed : every (GhostNGram.checkLocal c5279M c5279S 1) c5279tr.values = true := by
  decide +kernel
theorem c5279t_closed : every (GhostNGram.checkLocal c5279M c5279S 1) c5279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5279tl c5279tr (by decide +kernel) c5279tl_closed c5279tr_closed
noncomputable def c5279 : VerifiedNonhalting4 := ⟨c5279M,
  GhostNGram.check_neverHalts c5279M c5279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5279t_closed)⟩
noncomputable def c5280M : Machine 4 := unpackMachine4 15371471497
noncomputable def c5280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f103f70fdf3f3c3100c0c3033f00f1
noncomputable def c5280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3038ccef33bff20fcb3f23fcb00e
noncomputable def c5280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5280tl c5280tr
noncomputable def c5280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5280t⟩
theorem c5280tl_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280tl.values = true := by
  decide +kernel
theorem c5280tr_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280tr.values = true := by
  decide +kernel
theorem c5280t_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5280tl c5280tr (by decide +kernel) c5280tl_closed c5280tr_closed
noncomputable def c5280 : VerifiedNonhalting4 := ⟨c5280M,
  GhostNGram.check_neverHalts c5280M c5280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5280t_closed)⟩
noncomputable def c5281M : Machine 4 := unpackMachine4 15371479497
noncomputable def c5281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7cfc00c0c3033f3c31
noncomputable def c5281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30ffff20fcb3f23fcb00e
noncomputable def c5281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5281tl c5281tr
noncomputable def c5281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5281t⟩
theorem c5281tl_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281tl.values = true := by
  decide +kernel
theorem c5281tr_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281tr.values = true := by
  decide +kernel
theorem c5281t_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5281tl c5281tr (by decide +kernel) c5281tl_closed c5281tr_closed
noncomputable def c5281 : VerifiedNonhalting4 := ⟨c5281M,
  GhostNGram.check_neverHalts c5281M c5281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5281t_closed)⟩
noncomputable def c5282M : Machine 4 := unpackMachine4 15371495497
noncomputable def c5282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fccfc0ff000c0c300fc3ff0
noncomputable def c5282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf3f7ff1f0f40fd0fc73f1f0c40f1c3c4ff1
noncomputable def c5282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5282tll c5282tlr
noncomputable def c5282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0338ff2ffc800e00c83f2cff4ffdfff73f2
noncomputable def c5282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcffcf38fce333bcce0f3bfce
noncomputable def c5282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c5282trl c5282trr
noncomputable def c5282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5282tl c5282tr
noncomputable def c5282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5282t⟩
theorem c5282tll_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tll.values = true := by
  decide +kernel
theorem c5282tlr_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tlr.values = true := by
  decide +kernel
theorem c5282tl_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5282tll c5282tlr (by decide +kernel) c5282tll_closed c5282tlr_closed
theorem c5282trl_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282trl.values = true := by
  decide +kernel
theorem c5282trr_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282trr.values = true := by
  decide +kernel
theorem c5282tr_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c5282trl c5282trr (by decide +kernel) c5282trl_closed c5282trr_closed
theorem c5282t_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5282tl c5282tr (by decide +kernel) c5282tl_closed c5282tr_closed
noncomputable def c5282 : VerifiedNonhalting4 := ⟨c5282M,
  GhostNGram.check_neverHalts c5282M c5282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5282t_closed)⟩
noncomputable def c5283M : Machine 4 := unpackMachine4 15371503497
noncomputable def c5283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f1f3f0ffc00c0c3033f3ffc
noncomputable def c5283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff1f0f70fd
noncomputable def c5283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c5283tll c5283tlr
noncomputable def c5283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xceffc800ec03b3f2fff40320fc8ff2
noncomputable def c5283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff3bc3ff3ff3ce333bcce0f38fce
noncomputable def c5283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c5283trl c5283trr
noncomputable def c5283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5283tl c5283tr
noncomputable def c5283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5283t⟩
theorem c5283tll_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tll.values = true := by
  decide +kernel
theorem c5283tlr_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tlr.values = true := by
  decide +kernel
theorem c5283tl_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c5283tll c5283tlr (by decide +kernel) c5283tll_closed c5283tlr_closed
theorem c5283trl_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283trl.values = true := by
  decide +kernel
theorem c5283trr_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283trr.values = true := by
  decide +kernel
theorem c5283tr_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c5283trl c5283trr (by decide +kernel) c5283trl_closed c5283trr_closed
theorem c5283t_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5283tl c5283tr (by decide +kernel) c5283tl_closed c5283tr_closed
noncomputable def c5283 : VerifiedNonhalting4 := ⟨c5283M,
  GhostNGram.check_neverHalts c5283M c5283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5283t_closed)⟩
noncomputable def c5284M : Machine 4 := unpackMachine4 15371511497
noncomputable def c5284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7cfc00c0c3033f3c31
noncomputable def c5284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33bff20fcb3f23fcb00e
noncomputable def c5284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5284tl c5284tr
noncomputable def c5284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5284t⟩
theorem c5284tl_closed : every (GhostNGram.checkLocal c5284M c5284S 1) c5284tl.values = true := by
  decide +kernel
theorem c5284tr_closed : every (GhostNGram.checkLocal c5284M c5284S 1) c5284tr.values = true := by
  decide +kernel
theorem c5284t_closed : every (GhostNGram.checkLocal c5284M c5284S 1) c5284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5284tl c5284tr (by decide +kernel) c5284tl_closed c5284tr_closed
noncomputable def c5284 : VerifiedNonhalting4 := ⟨c5284M,
  GhostNGram.check_neverHalts c5284M c5284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5284t_closed)⟩
noncomputable def c5285M : Machine 4 := unpackMachine4 15374567497
noncomputable def c5285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0cfcf3f3c31
noncomputable def c5285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03fc0fccceffc80cec33bcce
noncomputable def c5285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5285tl c5285tr
noncomputable def c5285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5285t⟩
theorem c5285tl_closed : every (GhostNGram.checkLocal c5285M c5285S 1) c5285tl.values = true := by
  decide +kernel
theorem c5285tr_closed : every (GhostNGram.checkLocal c5285M c5285S 1) c5285tr.values = true := by
  decide +kernel
theorem c5285t_closed : every (GhostNGram.checkLocal c5285M c5285S 1) c5285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5285tl c5285tr (by decide +kernel) c5285tl_closed c5285tr_closed
noncomputable def c5285 : VerifiedNonhalting4 := ⟨c5285M,
  GhostNGram.check_neverHalts c5285M c5285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5285t_closed)⟩
noncomputable def c5286M : Machine 4 := unpackMachine4 15764967497
noncomputable def c5286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f0ffcce0fc8cce330ccfcf0c4f3c00c033cfcf00f1
noncomputable def c5286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5286t⟩
theorem c5286t_closed : every (GhostNGram.checkLocal c5286M c5286S 1) c5286t.values = true := by
  decide +kernel
noncomputable def c5286 : VerifiedNonhalting4 := ⟨c5286M,
  GhostNGram.check_neverHalts c5286M c5286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5286t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
