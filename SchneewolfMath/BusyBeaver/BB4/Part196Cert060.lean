import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5165M : Machine 4 := unpackMachine4 18946295357
noncomputable def c5165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0df03430d003403103c4c0d3f30cccf330c0c00c000cf033fcc
noncomputable def c5165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc3303c83f2fccfc3f
noncomputable def c5165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c5165tl c5165tr
noncomputable def c5165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5165t⟩
theorem c5165tl_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165tl.values = true := by
  decide +kernel
theorem c5165tr_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165tr.values = true := by
  decide +kernel
theorem c5165t_closed : every (GhostNGram.checkLocal c5165M c5165S 1) c5165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c5165tl c5165tr (by decide +kernel) c5165tl_closed c5165tr_closed
noncomputable def c5165 : VerifiedNonhalting4 := ⟨c5165M,
  GhostNGram.check_neverHalts c5165M c5165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5165t_closed)⟩
noncomputable def c5166M : Machine 4 := unpackMachine4 18946303357
noncomputable def c5166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37fcc00c7ccc00c0ccc3f300f1
noncomputable def c5166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330fff330fcbc33f3cfc3f
noncomputable def c5166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5166tl c5166tr
noncomputable def c5166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5166t⟩
theorem c5166tl_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166tl.values = true := by
  decide +kernel
theorem c5166tr_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166tr.values = true := by
  decide +kernel
theorem c5166t_closed : every (GhostNGram.checkLocal c5166M c5166S 1) c5166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5166tl c5166tr (by decide +kernel) c5166tl_closed c5166tr_closed
noncomputable def c5166 : VerifiedNonhalting4 := ⟨c5166M,
  GhostNGram.check_neverHalts c5166M c5166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5166t_closed)⟩
noncomputable def c5167M : Machine 4 := unpackMachine4 18946319357
noncomputable def c5167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fc340f20c340f10fc4f0dff33ccc3f300cc00c00f03330331
noncomputable def c5167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccff00ffcf3ffccf3330cfc33fcccc3f
noncomputable def c5167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c5167tl c5167tr
noncomputable def c5167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5167t⟩
theorem c5167tl_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167tl.values = true := by
  decide +kernel
theorem c5167tr_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167tr.values = true := by
  decide +kernel
theorem c5167t_closed : every (GhostNGram.checkLocal c5167M c5167S 1) c5167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c5167tl c5167tr (by decide +kernel) c5167tl_closed c5167tr_closed
noncomputable def c5167 : VerifiedNonhalting4 := ⟨c5167M,
  GhostNGram.check_neverHalts c5167M c5167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5167t_closed)⟩
noncomputable def c5168M : Machine 4 := unpackMachine4 18946335357
noncomputable def c5168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0ffffd0ff4ffd0fc8f3d03c433d333003033c3cf0f333f3d
noncomputable def c5168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5168t⟩
theorem c5168t_closed : every (GhostNGram.checkLocal c5168M c5168S 1) c5168t.values = true := by
  decide +kernel
noncomputable def c5168 : VerifiedNonhalting4 := ⟨c5168M,
  GhostNGram.check_neverHalts c5168M c5168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5168t_closed)⟩
noncomputable def c5169M : Machine 4 := unpackMachine4 18946351357
noncomputable def c5169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0cc33d3cf7ccc00c0ccc03c7f3d
noncomputable def c5169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5169t⟩
theorem c5169t_closed : every (GhostNGram.checkLocal c5169M c5169S 1) c5169t.values = true := by
  decide +kernel
noncomputable def c5169 : VerifiedNonhalting4 := ⟨c5169M,
  GhostNGram.check_neverHalts c5169M c5169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5169t_closed)⟩
noncomputable def c5170M : Machine 4 := unpackMachine4 18946359357
noncomputable def c5170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8f3d03c433dfcf4fccff33ccc00c0ccc0f30331
noncomputable def c5170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330ffcf3fccccf33fcfc3f
noncomputable def c5170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5170tl c5170tr
noncomputable def c5170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5170t⟩
theorem c5170tl_closed : every (GhostNGram.checkLocal c5170M c5170S 1) c5170tl.values = true := by
  decide +kernel
theorem c5170tr_closed : every (GhostNGram.checkLocal c5170M c5170S 1) c5170tr.values = true := by
  decide +kernel
theorem c5170t_closed : every (GhostNGram.checkLocal c5170M c5170S 1) c5170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5170tl c5170tr (by decide +kernel) c5170tl_closed c5170tr_closed
noncomputable def c5170 : VerifiedNonhalting4 := ⟨c5170M,
  GhostNGram.check_neverHalts c5170M c5170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5170t_closed)⟩
noncomputable def c5171M : Machine 4 := unpackMachine4 18946375357
noncomputable def c5171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf43f10cc40f10cf7ccc3f300cc00c00f03333fcc
noncomputable def c5171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330fff330fcbc33f3cfc3f
noncomputable def c5171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5171tl c5171tr
noncomputable def c5171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5171t⟩
theorem c5171tl_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tl.values = true := by
  decide +kernel
theorem c5171tr_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171tr.values = true := by
  decide +kernel
theorem c5171t_closed : every (GhostNGram.checkLocal c5171M c5171S 1) c5171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5171tl c5171tr (by decide +kernel) c5171tl_closed c5171tr_closed
noncomputable def c5171 : VerifiedNonhalting4 := ⟨c5171M,
  GhostNGram.check_neverHalts c5171M c5171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5171t_closed)⟩
noncomputable def c5172M : Machine 4 := unpackMachine4 18946383357
noncomputable def c5172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7f3d0cf4f3d03f7fcc03c7ccc00c0ccc3f303f1
noncomputable def c5172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cc3f23ff7ffdf0cfff3
noncomputable def c5172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5172tl c5172tr
noncomputable def c5172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5172t⟩
theorem c5172tl_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tl.values = true := by
  decide +kernel
theorem c5172tr_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172tr.values = true := by
  decide +kernel
theorem c5172t_closed : every (GhostNGram.checkLocal c5172M c5172S 1) c5172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5172tl c5172tr (by decide +kernel) c5172tl_closed c5172tr_closed
noncomputable def c5172 : VerifiedNonhalting4 := ⟨c5172M,
  GhostNGram.check_neverHalts c5172M c5172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5172t_closed)⟩
noncomputable def c5173M : Machine 4 := unpackMachine4 18946399357
noncomputable def c5173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f0ccf3d0fc433dfcf4fccff30ccc00c03f0f3300f1
noncomputable def c5173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c5173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5173tl c5173tr
noncomputable def c5173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5173t⟩
theorem c5173tl_closed : every (GhostNGram.checkLocal c5173M c5173S 1) c5173tl.values = true := by
  decide +kernel
theorem c5173tr_closed : every (GhostNGram.checkLocal c5173M c5173S 1) c5173tr.values = true := by
  decide +kernel
theorem c5173t_closed : every (GhostNGram.checkLocal c5173M c5173S 1) c5173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5173tl c5173tr (by decide +kernel) c5173tl_closed c5173tr_closed
noncomputable def c5173 : VerifiedNonhalting4 := ⟨c5173M,
  GhostNGram.check_neverHalts c5173M c5173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5173t_closed)⟩
noncomputable def c5174M : Machine 4 := unpackMachine4 18965447377
noncomputable def c5174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf333c0c00c000c30300cc
noncomputable def c5174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038332ff300f100c83f2
noncomputable def c5174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c5174tll c5174tlr
noncomputable def c5174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf3fccccf3f0ccf0efc38c333cccff3
noncomputable def c5174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c5174tl c5174tr
noncomputable def c5174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5174t⟩
theorem c5174tll_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174tll.values = true := by
  decide +kernel
theorem c5174tlr_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174tlr.values = true := by
  decide +kernel
theorem c5174tl_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c5174tll c5174tlr (by decide +kernel) c5174tll_closed c5174tlr_closed
theorem c5174tr_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174tr.values = true := by
  decide +kernel
theorem c5174t_closed : every (GhostNGram.checkLocal c5174M c5174S 1) c5174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c5174tl c5174tr (by decide +kernel) c5174tl_closed c5174tr_closed
noncomputable def c5174 : VerifiedNonhalting4 := ⟨c5174M,
  GhostNGram.check_neverHalts c5174M c5174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5174t_closed)⟩
noncomputable def c5175M : Machine 4 := unpackMachine4 18975047377
noncomputable def c5175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc383f20fc43320c3bfcc0f30fcc333003003c00ccf3300f1
noncomputable def c5175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfcc3ff0fccffffcfcf33fcff33f0ccf3333cc03f
noncomputable def c5175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c5175tl c5175tr
noncomputable def c5175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5175t⟩
theorem c5175tl_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175tl.values = true := by
  decide +kernel
theorem c5175tr_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175tr.values = true := by
  decide +kernel
theorem c5175t_closed : every (GhostNGram.checkLocal c5175M c5175S 1) c5175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c5175tl c5175tr (by decide +kernel) c5175tl_closed c5175tr_closed
noncomputable def c5175 : VerifiedNonhalting4 := ⟨c5175M,
  GhostNGram.check_neverHalts c5175M c5175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5175t_closed)⟩
noncomputable def c5176M : Machine 4 := unpackMachine4 18997447377
noncomputable def c5176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20cf83f1ff300f10ccbccc0f300cc00c00f03330fcc
noncomputable def c5176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffcf33fcff33fcfbc3333cfff3
noncomputable def c5176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c5176tl c5176tr
noncomputable def c5176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5176t⟩
theorem c5176tl_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176tl.values = true := by
  decide +kernel
theorem c5176tr_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176tr.values = true := by
  decide +kernel
theorem c5176t_closed : every (GhostNGram.checkLocal c5176M c5176S 1) c5176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c5176tl c5176tr (by decide +kernel) c5176tl_closed c5176tr_closed
noncomputable def c5176 : VerifiedNonhalting4 := ⟨c5176M,
  GhostNGram.check_neverHalts c5176M c5176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5176t_closed)⟩
noncomputable def c5177M : Machine 4 := unpackMachine4 19007047377
noncomputable def c5177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0cc33e0fc43f23cf8fccff30ccc00c03f0f3300f1
noncomputable def c5177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c5177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5177tl c5177tr
noncomputable def c5177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5177t⟩
theorem c5177tl_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177tl.values = true := by
  decide +kernel
theorem c5177tr_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177tr.values = true := by
  decide +kernel
theorem c5177t_closed : every (GhostNGram.checkLocal c5177M c5177S 1) c5177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5177tl c5177tr (by decide +kernel) c5177tl_closed c5177tr_closed
noncomputable def c5177 : VerifiedNonhalting4 := ⟨c5177M,
  GhostNGram.check_neverHalts c5177M c5177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5177t_closed)⟩
noncomputable def c5178M : Machine 4 := unpackMachine4 18946247397
noncomputable def c5178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc33303c43f10fc83cc3f30ccc00c00f0f333fcc
noncomputable def c5178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cfcf3ffccf3f
noncomputable def c5178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5178tl c5178tr
noncomputable def c5178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5178t⟩
theorem c5178tl_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tl.values = true := by
  decide +kernel
theorem c5178tr_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178tr.values = true := by
  decide +kernel
theorem c5178t_closed : every (GhostNGram.checkLocal c5178M c5178S 1) c5178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5178tl c5178tr (by decide +kernel) c5178tl_closed c5178tr_closed
noncomputable def c5178 : VerifiedNonhalting4 := ⟨c5178M,
  GhostNGram.check_neverHalts c5178M c5178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5178t_closed)⟩
noncomputable def c5179M : Machine 4 := unpackMachine4 18946295437
noncomputable def c5179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3cfc3ff3f3c0cf0f3c33f3ff0f3c0ff0fcc0030f0c033033c3c3c
noncomputable def c5179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fff330fcbc333f34ccdf3343cdff37cf3
noncomputable def c5179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5179tl c5179tr
noncomputable def c5179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5179t⟩
theorem c5179tl_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tl.values = true := by
  decide +kernel
theorem c5179tr_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179tr.values = true := by
  decide +kernel
theorem c5179t_closed : every (GhostNGram.checkLocal c5179M c5179S 1) c5179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5179tl c5179tr (by decide +kernel) c5179tl_closed c5179tr_closed
noncomputable def c5179 : VerifiedNonhalting4 := ⟨c5179M,
  GhostNGram.check_neverHalts c5179M c5179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5179t_closed)⟩
noncomputable def c5180M : Machine 4 := unpackMachine4 18946303437
noncomputable def c5180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c5180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff003103c4c0d
noncomputable def c5180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5180tll c5180tlr
noncomputable def c5180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c5180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c5180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c5180trl c5180trr
noncomputable def c5180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c5180tl c5180tr
noncomputable def c5180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5180t⟩
theorem c5180tll_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tll.values = true := by
  decide +kernel
theorem c5180tlr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tlr.values = true := by
  decide +kernel
theorem c5180tl_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5180tll c5180tlr (by decide +kernel) c5180tll_closed c5180tlr_closed
theorem c5180trl_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180trl.values = true := by
  decide +kernel
theorem c5180trr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180trr.values = true := by
  decide +kernel
theorem c5180tr_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c5180trl c5180trr (by decide +kernel) c5180trl_closed c5180trr_closed
theorem c5180t_closed : every (GhostNGram.checkLocal c5180M c5180S 1) c5180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c5180tl c5180tr (by decide +kernel) c5180tl_closed c5180tr_closed
noncomputable def c5180 : VerifiedNonhalting4 := ⟨c5180M,
  GhostNGram.check_neverHalts c5180M c5180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5180t_closed)⟩
noncomputable def c5181M : Machine 4 := unpackMachine4 18946319437
noncomputable def c5181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c5181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcffcf30fcbc3333cfc3f
noncomputable def c5181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5181tl c5181tr
noncomputable def c5181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5181t⟩
theorem c5181tl_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tl.values = true := by
  decide +kernel
theorem c5181tr_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181tr.values = true := by
  decide +kernel
theorem c5181t_closed : every (GhostNGram.checkLocal c5181M c5181S 1) c5181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5181tl c5181tr (by decide +kernel) c5181tl_closed c5181tr_closed
noncomputable def c5181 : VerifiedNonhalting4 := ⟨c5181M,
  GhostNGram.check_neverHalts c5181M c5181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5181t_closed)⟩
noncomputable def c5182M : Machine 4 := unpackMachine4 18946375437
noncomputable def c5182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5182t⟩
theorem c5182t_closed : every (GhostNGram.checkLocal c5182M c5182S 1) c5182t.values = true := by
  decide +kernel
noncomputable def c5182 : VerifiedNonhalting4 := ⟨c5182M,
  GhostNGram.check_neverHalts c5182M c5182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5182t_closed)⟩
noncomputable def c5183M : Machine 4 := unpackMachine4 18946383437
noncomputable def c5183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4cfc00c3c30f0f3cfc
noncomputable def c5183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c5183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5183tl c5183tr
noncomputable def c5183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5183t⟩
theorem c5183tl_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tl.values = true := by
  decide +kernel
theorem c5183tr_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183tr.values = true := by
  decide +kernel
theorem c5183t_closed : every (GhostNGram.checkLocal c5183M c5183S 1) c5183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5183tl c5183tr (by decide +kernel) c5183tl_closed c5183tr_closed
noncomputable def c5183 : VerifiedNonhalting4 := ⟨c5183M,
  GhostNGram.check_neverHalts c5183M c5183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5183t_closed)⟩
noncomputable def c5184M : Machine 4 := unpackMachine4 18946399437
noncomputable def c5184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd33f0030f0c3c3cf3f03f2
noncomputable def c5184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5184t⟩
theorem c5184t_closed : every (GhostNGram.checkLocal c5184M c5184S 1) c5184t.values = true := by
  decide +kernel
noncomputable def c5184 : VerifiedNonhalting4 := ⟨c5184M,
  GhostNGram.check_neverHalts c5184M c5184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5184t_closed)⟩
noncomputable def c5185M : Machine 4 := unpackMachine4 18946271457
noncomputable def c5185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034cfc00c00fcc3f3cfc
noncomputable def c5185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffff20fcb3f23fc8c33
noncomputable def c5185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5185tl c5185tr
noncomputable def c5185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5185t⟩
theorem c5185tl_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tl.values = true := by
  decide +kernel
theorem c5185tr_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185tr.values = true := by
  decide +kernel
theorem c5185t_closed : every (GhostNGram.checkLocal c5185M c5185S 1) c5185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5185tl c5185tr (by decide +kernel) c5185tl_closed c5185tr_closed
noncomputable def c5185 : VerifiedNonhalting4 := ⟨c5185M,
  GhostNGram.check_neverHalts c5185M c5185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5185t_closed)⟩
noncomputable def c5186M : Machine 4 := unpackMachine4 18946279457
noncomputable def c5186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf0343cdcf37cfc03c7cf000c0cf033f30f1
noncomputable def c5186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3f03ff0ffc0cfc33cfc8ff2ffc8c3f
noncomputable def c5186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5186tl c5186tr
noncomputable def c5186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5186t⟩
theorem c5186tl_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tl.values = true := by
  decide +kernel
theorem c5186tr_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186tr.values = true := by
  decide +kernel
theorem c5186t_closed : every (GhostNGram.checkLocal c5186M c5186S 1) c5186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5186tl c5186tr (by decide +kernel) c5186tl_closed c5186tr_closed
noncomputable def c5186 : VerifiedNonhalting4 := ⟨c5186M,
  GhostNGram.check_neverHalts c5186M c5186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5186t_closed)⟩
noncomputable def c5187M : Machine 4 := unpackMachine4 18946303457
noncomputable def c5187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0cc0f20fc8c3f30340f10037cfc00c0cfc00c7c0d
noncomputable def c5187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5187t⟩
theorem c5187t_closed : every (GhostNGram.checkLocal c5187M c5187S 1) c5187t.values = true := by
  decide +kernel
noncomputable def c5187 : VerifiedNonhalting4 := ⟨c5187M,
  GhostNGram.check_neverHalts c5187M c5187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5187t_closed)⟩
noncomputable def c5188M : Machine 4 := unpackMachine4 18946351457
noncomputable def c5188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0cfc3f03c7c3d00c0cfcf3f3c32
noncomputable def c5188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5188t⟩
theorem c5188t_closed : every (GhostNGram.checkLocal c5188M c5188S 1) c5188t.values = true := by
  decide +kernel
noncomputable def c5188 : VerifiedNonhalting4 := ⟨c5188M,
  GhostNGram.check_neverHalts c5188M c5188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5188t_closed)⟩
noncomputable def c5189M : Machine 4 := unpackMachine4 18946383457
noncomputable def c5189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c0cfcf3f03f1
noncomputable def c5189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffff43f2f0cccff
noncomputable def c5189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5189tl c5189tr
noncomputable def c5189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5189t⟩
theorem c5189tl_closed : every (GhostNGram.checkLocal c5189M c5189S 1) c5189tl.values = true := by
  decide +kernel
theorem c5189tr_closed : every (GhostNGram.checkLocal c5189M c5189S 1) c5189tr.values = true := by
  decide +kernel
theorem c5189t_closed : every (GhostNGram.checkLocal c5189M c5189S 1) c5189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5189tl c5189tr (by decide +kernel) c5189tl_closed c5189tr_closed
noncomputable def c5189 : VerifiedNonhalting4 := ⟨c5189M,
  GhostNGram.check_neverHalts c5189M c5189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5189t_closed)⟩
noncomputable def c5190M : Machine 4 := unpackMachine4 18952647477
noncomputable def c5190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0ef0cc0f133cbcfc00c0cfcc0c7cf2
noncomputable def c5190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5190t⟩
theorem c5190t_closed : every (GhostNGram.checkLocal c5190M c5190S 1) c5190t.values = true := by
  decide +kernel
noncomputable def c5190 : VerifiedNonhalting4 := ⟨c5190M,
  GhostNGram.check_neverHalts c5190M c5190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5190t_closed)⟩
noncomputable def c5191M : Machine 4 := unpackMachine4 18946247537
noncomputable def c5191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fcbc3333fc0f13ff3ffcf3f00300fc0cfc0ff03f1
noncomputable def c5191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5191t⟩
theorem c5191t_closed : every (GhostNGram.checkLocal c5191M c5191S 1) c5191t.values = true := by
  decide +kernel
noncomputable def c5191 : VerifiedNonhalting4 := ⟨c5191M,
  GhostNGram.check_neverHalts c5191M c5191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5191t_closed)⟩
noncomputable def c5192M : Machine 4 := unpackMachine4 18946263557
noncomputable def c5192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340f1c3c7cfc00c0cfc00c400d
noncomputable def c5192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3fcfc8ff203cb0f20fcbff2
noncomputable def c5192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5192tl c5192tr
noncomputable def c5192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5192t⟩
theorem c5192tl_closed : every (GhostNGram.checkLocal c5192M c5192S 1) c5192tl.values = true := by
  decide +kernel
theorem c5192tr_closed : every (GhostNGram.checkLocal c5192M c5192S 1) c5192tr.values = true := by
  decide +kernel
theorem c5192t_closed : every (GhostNGram.checkLocal c5192M c5192S 1) c5192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5192tl c5192tr (by decide +kernel) c5192tl_closed c5192tr_closed
noncomputable def c5192 : VerifiedNonhalting4 := ⟨c5192M,
  GhostNGram.check_neverHalts c5192M c5192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5192t_closed)⟩
noncomputable def c5193M : Machine 4 := unpackMachine4 18946279557
noncomputable def c5193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3cd3f37fcd03c70f100c0cfcf3f03cd
noncomputable def c5193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f3fcbff2f0cfc3f
noncomputable def c5193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5193tl c5193tr
noncomputable def c5193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5193t⟩
theorem c5193tl_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193tl.values = true := by
  decide +kernel
theorem c5193tr_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193tr.values = true := by
  decide +kernel
theorem c5193t_closed : every (GhostNGram.checkLocal c5193M c5193S 1) c5193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5193tl c5193tr (by decide +kernel) c5193tl_closed c5193tr_closed
noncomputable def c5193 : VerifiedNonhalting4 := ⟨c5193M,
  GhostNGram.check_neverHalts c5193M c5193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5193t_closed)⟩
noncomputable def c5194M : Machine 4 := unpackMachine4 18946295557
noncomputable def c5194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340f13ff3ffc0337f3c33f033c00c03303cf3cfc
noncomputable def c5194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cc3f23f37fcdf0cfff3
noncomputable def c5194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5194tl c5194tr
noncomputable def c5194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5194t⟩
theorem c5194tl_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194tl.values = true := by
  decide +kernel
theorem c5194tr_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194tr.values = true := by
  decide +kernel
theorem c5194t_closed : every (GhostNGram.checkLocal c5194M c5194S 1) c5194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5194tl c5194tr (by decide +kernel) c5194tl_closed c5194tr_closed
noncomputable def c5194 : VerifiedNonhalting4 := ⟨c5194M,
  GhostNGram.check_neverHalts c5194M c5194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5194t_closed)⟩
noncomputable def c5195M : Machine 4 := unpackMachine4 18946303557
noncomputable def c5195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3c37f0df03400d303430d0cc7ffc00c7cfc00c0cfc3ff00f1
noncomputable def c5195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffffcff33f3cc3f2ff340f2f0ccc3f
noncomputable def c5195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5195tl c5195tr
noncomputable def c5195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5195t⟩
theorem c5195tl_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tl.values = true := by
  decide +kernel
theorem c5195tr_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195tr.values = true := by
  decide +kernel
theorem c5195t_closed : every (GhostNGram.checkLocal c5195M c5195S 1) c5195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5195tl c5195tr (by decide +kernel) c5195tl_closed c5195tr_closed
noncomputable def c5195 : VerifiedNonhalting4 := ⟨c5195M,
  GhostNGram.check_neverHalts c5195M c5195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5195t_closed)⟩
noncomputable def c5196M : Machine 4 := unpackMachine4 18946319557
noncomputable def c5196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcbc333f343f10f37fcdfff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c5196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3fccccf33fcc33f
noncomputable def c5196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5196tl c5196tr
noncomputable def c5196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5196t⟩
theorem c5196tl_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tl.values = true := by
  decide +kernel
theorem c5196tr_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196tr.values = true := by
  decide +kernel
theorem c5196t_closed : every (GhostNGram.checkLocal c5196M c5196S 1) c5196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5196tl c5196tr (by decide +kernel) c5196tl_closed c5196tr_closed
noncomputable def c5196 : VerifiedNonhalting4 := ⟨c5196M,
  GhostNGram.check_neverHalts c5196M c5196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5196t_closed)⟩
noncomputable def c5197M : Machine 4 := unpackMachine4 18946335557
noncomputable def c5197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffffd0fcbc3303c43fd00c0cfcf3f0ffd
noncomputable def c5197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5197t⟩
theorem c5197t_closed : every (GhostNGram.checkLocal c5197M c5197S 1) c5197t.values = true := by
  decide +kernel
noncomputable def c5197 : VerifiedNonhalting4 := ⟨c5197M,
  GhostNGram.check_neverHalts c5197M c5197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5197t_closed)⟩
noncomputable def c5198M : Machine 4 := unpackMachine4 18946359557
noncomputable def c5198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc33f0fc3fd3ff7cfc00c0cfc03c7ffd
noncomputable def c5198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5198t⟩
theorem c5198t_closed : every (GhostNGram.checkLocal c5198M c5198S 1) c5198t.values = true := by
  decide +kernel
noncomputable def c5198 : VerifiedNonhalting4 := ⟨c5198M,
  GhostNGram.check_neverHalts c5198M c5198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5198t_closed)⟩
noncomputable def c5199M : Machine 4 := unpackMachine4 18946375557
noncomputable def c5199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c5199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c5199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5199tl c5199tr
noncomputable def c5199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5199t⟩
theorem c5199tl_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199tl.values = true := by
  decide +kernel
theorem c5199tr_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199tr.values = true := by
  decide +kernel
theorem c5199t_closed : every (GhostNGram.checkLocal c5199M c5199S 1) c5199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5199tl c5199tr (by decide +kernel) c5199tl_closed c5199tr_closed
noncomputable def c5199 : VerifiedNonhalting4 := ⟨c5199M,
  GhostNGram.check_neverHalts c5199M c5199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5199t_closed)⟩
noncomputable def c5200M : Machine 4 := unpackMachine4 18946383557
noncomputable def c5200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc3f2f0cccff3ff43f10ff7cfc00c0cfc03c7ffd
noncomputable def c5200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5200t⟩
theorem c5200t_closed : every (GhostNGram.checkLocal c5200M c5200S 1) c5200t.values = true := by
  decide +kernel
noncomputable def c5200 : VerifiedNonhalting4 := ⟨c5200M,
  GhostNGram.check_neverHalts c5200M c5200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5200t_closed)⟩
noncomputable def c5201M : Machine 4 := unpackMachine4 18946399557
noncomputable def c5201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0fc43fd3ff7cfc00c03f033f00f1
noncomputable def c5201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5201tl c5201tr
noncomputable def c5201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5201t⟩
theorem c5201tl_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201tl.values = true := by
  decide +kernel
theorem c5201tr_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201tr.values = true := by
  decide +kernel
theorem c5201t_closed : every (GhostNGram.checkLocal c5201M c5201S 1) c5201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5201tl c5201tr (by decide +kernel) c5201tl_closed c5201tr_closed
noncomputable def c5201 : VerifiedNonhalting4 := ⟨c5201M,
  GhostNGram.check_neverHalts c5201M c5201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5201t_closed)⟩
noncomputable def c5202M : Machine 4 := unpackMachine4 18965447577
noncomputable def c5202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cce0338cce03cbffc03c43f2f3f3f3c33f033c00c03303cf0ffc
noncomputable def c5202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc333f3bfcefccfc3f
noncomputable def c5202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5202tl c5202tr
noncomputable def c5202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5202t⟩
theorem c5202tl_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202tl.values = true := by
  decide +kernel
theorem c5202tr_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202tr.values = true := by
  decide +kernel
theorem c5202t_closed : every (GhostNGram.checkLocal c5202M c5202S 1) c5202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5202tl c5202tr (by decide +kernel) c5202tl_closed c5202tr_closed
noncomputable def c5202 : VerifiedNonhalting4 := ⟨c5202M,
  GhostNGram.check_neverHalts c5202M c5202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5202t_closed)⟩
noncomputable def c5203M : Machine 4 := unpackMachine4 18975047577
noncomputable def c5203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc330f383f10fc8fcefff03fc3ff0cfc00c00f0f3f00f1
noncomputable def c5203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3fccccf33fcc33f
noncomputable def c5203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5203tl c5203tr
noncomputable def c5203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5203t⟩
theorem c5203tl_closed : every (GhostNGram.checkLocal c5203M c5203S 1) c5203tl.values = true := by
  decide +kernel
theorem c5203tr_closed : every (GhostNGram.checkLocal c5203M c5203S 1) c5203tr.values = true := by
  decide +kernel
theorem c5203t_closed : every (GhostNGram.checkLocal c5203M c5203S 1) c5203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5203tl c5203tr (by decide +kernel) c5203tl_closed c5203tr_closed
noncomputable def c5203 : VerifiedNonhalting4 := ⟨c5203M,
  GhostNGram.check_neverHalts c5203M c5203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5203t_closed)⟩
noncomputable def c5204M : Machine 4 := unpackMachine4 18997447577
noncomputable def c5204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c5204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c5204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5204tl c5204tr
noncomputable def c5204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5204t⟩
theorem c5204tl_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204tl.values = true := by
  decide +kernel
theorem c5204tr_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204tr.values = true := by
  decide +kernel
theorem c5204t_closed : every (GhostNGram.checkLocal c5204M c5204S 1) c5204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5204tl c5204tr (by decide +kernel) c5204tl_closed c5204tr_closed
noncomputable def c5204 : VerifiedNonhalting4 := ⟨c5204M,
  GhostNGram.check_neverHalts c5204M c5204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5204t_closed)⟩
noncomputable def c5205M : Machine 4 := unpackMachine4 19007047577
noncomputable def c5205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe0fc43f20ffbcfc00c03f033f00f1
noncomputable def c5205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c5205tl c5205tr
noncomputable def c5205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5205t⟩
theorem c5205tl_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205tl.values = true := by
  decide +kernel
theorem c5205tr_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205tr.values = true := by
  decide +kernel
theorem c5205t_closed : every (GhostNGram.checkLocal c5205M c5205S 1) c5205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c5205tl c5205tr (by decide +kernel) c5205tl_closed c5205tr_closed
noncomputable def c5205 : VerifiedNonhalting4 := ⟨c5205M,
  GhostNGram.check_neverHalts c5205M c5205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5205t_closed)⟩
noncomputable def c5206M : Machine 4 := unpackMachine4 18946247597
noncomputable def c5206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f2f0cfcfc00c0cfc03c7c3f
noncomputable def c5206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5206t⟩
theorem c5206t_closed : every (GhostNGram.checkLocal c5206M c5206S 1) c5206t.values = true := by
  decide +kernel
noncomputable def c5206 : VerifiedNonhalting4 := ⟨c5206M,
  GhostNGram.check_neverHalts c5206M c5206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5206t_closed)⟩
noncomputable def c5207M : Machine 4 := unpackMachine4 19010255237
noncomputable def c5207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccff2ffcbc3f0fc8ccdf3340f100c300cc3c73f2
noncomputable def c5207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5207t⟩
theorem c5207t_closed : every (GhostNGram.checkLocal c5207M c5207S 1) c5207t.values = true := by
  decide +kernel
noncomputable def c5207 : VerifiedNonhalting4 := ⟨c5207M,
  GhostNGram.check_neverHalts c5207M c5207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5207t_closed)⟩
noncomputable def c5208M : Machine 4 := unpackMachine4 19010255257
noncomputable def c5208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23337ccd03c80f100c300c00c70f1
noncomputable def c5208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33cfc8ff2ffc8c3f
noncomputable def c5208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5208tl c5208tr
noncomputable def c5208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5208t⟩
theorem c5208tl_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tl.values = true := by
  decide +kernel
theorem c5208tr_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208tr.values = true := by
  decide +kernel
theorem c5208t_closed : every (GhostNGram.checkLocal c5208M c5208S 1) c5208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5208tl c5208tr (by decide +kernel) c5208tl_closed c5208tr_closed
noncomputable def c5208 : VerifiedNonhalting4 := ⟨c5208M,
  GhostNGram.check_neverHalts c5208M c5208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5208t_closed)⟩
noncomputable def c5209M : Machine 4 := unpackMachine4 19010255277
noncomputable def c5209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c000cc0330f1
noncomputable def c5209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffff20fcb3f23fc8c33
noncomputable def c5209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5209tl c5209tr
noncomputable def c5209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5209t⟩
theorem c5209tl_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209tl.values = true := by
  decide +kernel
theorem c5209tr_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209tr.values = true := by
  decide +kernel
theorem c5209t_closed : every (GhostNGram.checkLocal c5209M c5209S 1) c5209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5209tl c5209tr (by decide +kernel) c5209tl_closed c5209tr_closed
noncomputable def c5209 : VerifiedNonhalting4 := ⟨c5209M,
  GhostNGram.check_neverHalts c5209M c5209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5209t_closed)⟩
noncomputable def c5210M : Machine 4 := unpackMachine4 19010255297
noncomputable def c5210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff00ccff2ffcbc330fc8ccdf3340f100c300cc3c73f2
noncomputable def c5210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5210t⟩
theorem c5210t_closed : every (GhostNGram.checkLocal c5210M c5210S 1) c5210t.values = true := by
  decide +kernel
noncomputable def c5210 : VerifiedNonhalting4 := ⟨c5210M,
  GhostNGram.check_neverHalts c5210M c5210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5210t_closed)⟩
noncomputable def c5211M : Machine 4 := unpackMachine4 19010255337
noncomputable def c5211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f23337ccdf0cf00c03c7c3000c0c3000300cd
noncomputable def c5211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5211t⟩
theorem c5211t_closed : every (GhostNGram.checkLocal c5211M c5211S 1) c5211t.values = true := by
  decide +kernel
noncomputable def c5211 : VerifiedNonhalting4 := ⟨c5211M,
  GhostNGram.check_neverHalts c5211M c5211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5211t_closed)⟩
noncomputable def c5212M : Machine 4 := unpackMachine4 19010255397
noncomputable def c5212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fcc330fc8033f0cc0cd333700c00c000c03c7ccd
noncomputable def c5212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5212t⟩
theorem c5212t_closed : every (GhostNGram.checkLocal c5212M c5212S 1) c5212t.values = true := by
  decide +kernel
noncomputable def c5212 : VerifiedNonhalting4 := ⟨c5212M,
  GhostNGram.check_neverHalts c5212M c5212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5212t_closed)⟩
noncomputable def c5213M : Machine 4 := unpackMachine4 19010255477
noncomputable def c5213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffffcb3f23fcbc3330c8ccdf3340f100c303cc3c43f2
noncomputable def c5213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5213t⟩
theorem c5213t_closed : every (GhostNGram.checkLocal c5213M c5213S 1) c5213t.values = true := by
  decide +kernel
noncomputable def c5213 : VerifiedNonhalting4 := ⟨c5213M,
  GhostNGram.check_neverHalts c5213M c5213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5213t_closed)⟩
noncomputable def c5214M : Machine 4 := unpackMachine4 19010255537
noncomputable def c5214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00f103f30fc0ff0ff0ffc3cf000c0cf00fc303c
noncomputable def c5214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fffcd0fc83cd3337ccd3f37c33
noncomputable def c5214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5214tl c5214tr
noncomputable def c5214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5214t⟩
theorem c5214tl_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214tl.values = true := by
  decide +kernel
theorem c5214tr_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214tr.values = true := by
  decide +kernel
theorem c5214t_closed : every (GhostNGram.checkLocal c5214M c5214S 1) c5214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5214tl c5214tr (by decide +kernel) c5214tl_closed c5214tr_closed
noncomputable def c5214 : VerifiedNonhalting4 := ⟨c5214M,
  GhostNGram.check_neverHalts c5214M c5214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5214t_closed)⟩
noncomputable def c5215M : Machine 4 := unpackMachine4 19010255597
noncomputable def c5215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0fc4ccdf3343fccff00fc00c303cc3f00f1
noncomputable def c5215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f33fcccf30fcbc33f3cfff3
noncomputable def c5215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5215tl c5215tr
noncomputable def c5215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5215t⟩
theorem c5215tl_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215tl.values = true := by
  decide +kernel
theorem c5215tr_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215tr.values = true := by
  decide +kernel
theorem c5215t_closed : every (GhostNGram.checkLocal c5215M c5215S 1) c5215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5215tl c5215tr (by decide +kernel) c5215tl_closed c5215tr_closed
noncomputable def c5215 : VerifiedNonhalting4 := ⟨c5215M,
  GhostNGram.check_neverHalts c5215M c5215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5215t_closed)⟩
noncomputable def c5216M : Machine 4 := unpackMachine4 19013471217
noncomputable def c5216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfff2c03bc3fcfcbccd0fcb0f100c00f13334ff2
noncomputable def c5216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5216t⟩
theorem c5216t_closed : every (GhostNGram.checkLocal c5216M c5216S 1) c5216t.values = true := by
  decide +kernel
noncomputable def c5216 : VerifiedNonhalting4 := ⟨c5216M,
  GhostNGram.check_neverHalts c5216M c5216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5216t_closed)⟩
noncomputable def c5217M : Machine 4 := unpackMachine4 19029471217
noncomputable def c5217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ff00e0fc800ef0cc0cd3337c3000c0c3003c7ccd
noncomputable def c5217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5217t⟩
theorem c5217t_closed : every (GhostNGram.checkLocal c5217M c5217S 1) c5217t.values = true := by
  decide +kernel
noncomputable def c5217 : VerifiedNonhalting4 := ⟨c5217M,
  GhostNGram.check_neverHalts c5217M c5217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5217t_closed)⟩
noncomputable def c5218M : Machine 4 := unpackMachine4 19045471217
noncomputable def c5218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334ccdf3370f100c0c3003c40cd
noncomputable def c5218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff03e3fcbff200fbc33
noncomputable def c5218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5218tl c5218tr
noncomputable def c5218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5218t⟩
theorem c5218tl_closed : every (GhostNGram.checkLocal c5218M c5218S 1) c5218tl.values = true := by
  decide +kernel
theorem c5218tr_closed : every (GhostNGram.checkLocal c5218M c5218S 1) c5218tr.values = true := by
  decide +kernel
theorem c5218t_closed : every (GhostNGram.checkLocal c5218M c5218S 1) c5218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5218tl c5218tr (by decide +kernel) c5218tl_closed c5218tr_closed
noncomputable def c5218 : VerifiedNonhalting4 := ⟨c5218M,
  GhostNGram.check_neverHalts c5218M c5218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5218t_closed)⟩
noncomputable def c5219M : Machine 4 := unpackMachine4 19061471217
noncomputable def c5219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0fc4ccdf334ff0ffc3cf000c0cf00fc00f1
noncomputable def c5219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fecff80fe0fcb03ec3fbc33
noncomputable def c5219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5219tl c5219tr
noncomputable def c5219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5219t⟩
theorem c5219tl_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219tl.values = true := by
  decide +kernel
theorem c5219tr_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219tr.values = true := by
  decide +kernel
theorem c5219t_closed : every (GhostNGram.checkLocal c5219M c5219S 1) c5219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5219tl c5219tr (by decide +kernel) c5219tl_closed c5219tr_closed
noncomputable def c5219 : VerifiedNonhalting4 := ⟨c5219M,
  GhostNGram.check_neverHalts c5219M c5219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5219t_closed)⟩
noncomputable def c5220M : Machine 4 := unpackMachine4 19010295257
noncomputable def c5220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffffc83f23fcbc3333340f1c3c4f0c00c030cfc33ccd
noncomputable def c5220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5220t⟩
theorem c5220t_closed : every (GhostNGram.checkLocal c5220M c5220S 1) c5220t.values = true := by
  decide +kernel
noncomputable def c5220 : VerifiedNonhalting4 := ⟨c5220M,
  GhostNGram.check_neverHalts c5220M c5220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5220t_closed)⟩
noncomputable def c5221M : Machine 4 := unpackMachine4 19010295277
noncomputable def c5221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0f13337ccd3c33f0c00c030ccc300f1
noncomputable def c5221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcbc33
noncomputable def c5221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5221tl c5221tr
noncomputable def c5221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5221t⟩
theorem c5221tl_closed : every (GhostNGram.checkLocal c5221M c5221S 1) c5221tl.values = true := by
  decide +kernel
theorem c5221tr_closed : every (GhostNGram.checkLocal c5221M c5221S 1) c5221tr.values = true := by
  decide +kernel
theorem c5221t_closed : every (GhostNGram.checkLocal c5221M c5221S 1) c5221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5221tl c5221tr (by decide +kernel) c5221tl_closed c5221tr_closed
noncomputable def c5221 : VerifiedNonhalting4 := ⟨c5221M,
  GhostNGram.check_neverHalts c5221M c5221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5221t_closed)⟩
noncomputable def c5222M : Machine 4 := unpackMachine4 19010295337
noncomputable def c5222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f37f0c03c4ccdf03030c00c000c3030f0c
noncomputable def c5222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff30fcbc33fccfc3f
noncomputable def c5222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5222tl c5222tr
noncomputable def c5222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5222t⟩
theorem c5222tl_closed : every (GhostNGram.checkLocal c5222M c5222S 1) c5222tl.values = true := by
  decide +kernel
theorem c5222tr_closed : every (GhostNGram.checkLocal c5222M c5222S 1) c5222tr.values = true := by
  decide +kernel
theorem c5222t_closed : every (GhostNGram.checkLocal c5222M c5222S 1) c5222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5222tl c5222tr (by decide +kernel) c5222tl_closed c5222tr_closed
noncomputable def c5222 : VerifiedNonhalting4 := ⟨c5222M,
  GhostNGram.check_neverHalts c5222M c5222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5222t_closed)⟩
noncomputable def c5223M : Machine 4 := unpackMachine4 19010295357
noncomputable def c5223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccd30340f10037c0dfc3030c3c30c0c00c000cf030031
noncomputable def c5223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc3303c83f2fccfc3f
noncomputable def c5223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5223tl c5223tr
noncomputable def c5223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5223t⟩
theorem c5223tl_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223tl.values = true := by
  decide +kernel
theorem c5223tr_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223tr.values = true := by
  decide +kernel
theorem c5223t_closed : every (GhostNGram.checkLocal c5223M c5223S 1) c5223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5223tl c5223tr (by decide +kernel) c5223tl_closed c5223tr_closed
noncomputable def c5223 : VerifiedNonhalting4 := ⟨c5223M,
  GhostNGram.check_neverHalts c5223M c5223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5223t_closed)⟩
noncomputable def c5224M : Machine 4 := unpackMachine4 19010295397
noncomputable def c5224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200ccfcd3337ccdff37f0c03c430c00c03303c300cd
noncomputable def c5224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffff300fff33f0ccf33f3ccc3f
noncomputable def c5224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c5224tl c5224tr
noncomputable def c5224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5224t⟩
theorem c5224tl_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224tl.values = true := by
  decide +kernel
theorem c5224tr_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224tr.values = true := by
  decide +kernel
theorem c5224t_closed : every (GhostNGram.checkLocal c5224M c5224S 1) c5224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c5224tl c5224tr (by decide +kernel) c5224tl_closed c5224tr_closed
noncomputable def c5224 : VerifiedNonhalting4 := ⟨c5224M,
  GhostNGram.check_neverHalts c5224M c5224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5224t_closed)⟩
noncomputable def c5225M : Machine 4 := unpackMachine4 19010295437
noncomputable def c5225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340f13cf3f3c3334ff0ffc0cf000c0330f3c033c
noncomputable def c5225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffcfc33ff343f2fccfc3f
noncomputable def c5225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5225tl c5225tr
noncomputable def c5225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5225t⟩
theorem c5225tl_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225tl.values = true := by
  decide +kernel
theorem c5225tr_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225tr.values = true := by
  decide +kernel
theorem c5225t_closed : every (GhostNGram.checkLocal c5225M c5225S 1) c5225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5225tl c5225tr (by decide +kernel) c5225tl_closed c5225tr_closed
noncomputable def c5225 : VerifiedNonhalting4 := ⟨c5225M,
  GhostNGram.check_neverHalts c5225M c5225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5225t_closed)⟩
noncomputable def c5226M : Machine 4 := unpackMachine4 19010295477
noncomputable def c5226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0cc0f13334f3c00c033cfcf3ccd
noncomputable def c5226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5226t⟩
theorem c5226t_closed : every (GhostNGram.checkLocal c5226M c5226S 1) c5226t.values = true := by
  decide +kernel
noncomputable def c5226 : VerifiedNonhalting4 := ⟨c5226M,
  GhostNGram.check_neverHalts c5226M c5226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5226t_closed)⟩
noncomputable def c5227M : Machine 4 := unpackMachine4 19010295497
noncomputable def c5227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff343f2f3343cd3f37f3c03c433c00c03303cf0ccd
noncomputable def c5227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c5227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5227tl c5227tr
noncomputable def c5227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5227t⟩
theorem c5227tl_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tl.values = true := by
  decide +kernel
theorem c5227tr_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227tr.values = true := by
  decide +kernel
theorem c5227t_closed : every (GhostNGram.checkLocal c5227M c5227S 1) c5227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5227tl c5227tr (by decide +kernel) c5227tl_closed c5227tr_closed
noncomputable def c5227 : VerifiedNonhalting4 := ⟨c5227M,
  GhostNGram.check_neverHalts c5227M c5227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5227t_closed)⟩
noncomputable def c5228M : Machine 4 := unpackMachine4 19010295537
noncomputable def c5228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c5228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccffcdf334fcd0fcbff3
noncomputable def c5228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5228tl c5228tr
noncomputable def c5228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5228t⟩
theorem c5228tl_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tl.values = true := by
  decide +kernel
theorem c5228tr_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228tr.values = true := by
  decide +kernel
theorem c5228t_closed : every (GhostNGram.checkLocal c5228M c5228S 1) c5228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5228tl c5228tr (by decide +kernel) c5228tl_closed c5228tr_closed
noncomputable def c5228 : VerifiedNonhalting4 := ⟨c5228M,
  GhostNGram.check_neverHalts c5228M c5228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5228t_closed)⟩
noncomputable def c5229M : Machine 4 := unpackMachine4 19010295557
noncomputable def c5229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff340cd3337ccd3cf3f3c00c03300cf00f1
noncomputable def c5229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c5229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5229tl c5229tr
noncomputable def c5229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5229t⟩
theorem c5229tl_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229tl.values = true := by
  decide +kernel
theorem c5229tr_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229tr.values = true := by
  decide +kernel
theorem c5229t_closed : every (GhostNGram.checkLocal c5229M c5229S 1) c5229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5229tl c5229tr (by decide +kernel) c5229tl_closed c5229tr_closed
noncomputable def c5229 : VerifiedNonhalting4 := ⟨c5229M,
  GhostNGram.check_neverHalts c5229M c5229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5229t_closed)⟩
noncomputable def c5230M : Machine 4 := unpackMachine4 19010295597
noncomputable def c5230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc33f334fcdff340f10fc4f3c00c033cfcf0ccd
noncomputable def c5230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c5230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5230tl c5230tr
noncomputable def c5230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5230t⟩
theorem c5230tl_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tl.values = true := by
  decide +kernel
theorem c5230tr_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230tr.values = true := by
  decide +kernel
theorem c5230t_closed : every (GhostNGram.checkLocal c5230M c5230S 1) c5230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5230tl c5230tr (by decide +kernel) c5230tl_closed c5230tr_closed
noncomputable def c5230 : VerifiedNonhalting4 := ⟨c5230M,
  GhostNGram.check_neverHalts c5230M c5230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5230t_closed)⟩
noncomputable def c5231M : Machine 4 := unpackMachine4 19010303217
noncomputable def c5231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccd3c37f0df334c0df0340f100c0031003430d
noncomputable def c5231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330fff330fcbc33f3cfc3f
noncomputable def c5231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5231tl c5231tr
noncomputable def c5231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5231t⟩
theorem c5231tl_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231tl.values = true := by
  decide +kernel
theorem c5231tr_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231tr.values = true := by
  decide +kernel
theorem c5231t_closed : every (GhostNGram.checkLocal c5231M c5231S 1) c5231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5231tl c5231tr (by decide +kernel) c5231tl_closed c5231tr_closed
noncomputable def c5231 : VerifiedNonhalting4 := ⟨c5231M,
  GhostNGram.check_neverHalts c5231M c5231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5231t_closed)⟩
noncomputable def c5232M : Machine 4 := unpackMachine4 19010319217
noncomputable def c5232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333fccffcd0fcbc33f3343cd00c00f13334fcd
noncomputable def c5232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33ff3ccff3ffccf3f
noncomputable def c5232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c5232tl c5232tr
noncomputable def c5232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5232t⟩
theorem c5232tl_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tl.values = true := by
  decide +kernel
theorem c5232tr_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232tr.values = true := by
  decide +kernel
theorem c5232t_closed : every (GhostNGram.checkLocal c5232M c5232S 1) c5232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c5232tl c5232tr (by decide +kernel) c5232tl_closed c5232tr_closed
noncomputable def c5232 : VerifiedNonhalting4 := ⟨c5232M,
  GhostNGram.check_neverHalts c5232M c5232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5232t_closed)⟩
noncomputable def c5233M : Machine 4 := unpackMachine4 19010335277
noncomputable def c5233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c0cf0330f1
noncomputable def c5233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffff20fcb3f23fc8c33
noncomputable def c5233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5233tl c5233tr
noncomputable def c5233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5233t⟩
theorem c5233tl_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233tl.values = true := by
  decide +kernel
theorem c5233tr_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233tr.values = true := by
  decide +kernel
theorem c5233t_closed : every (GhostNGram.checkLocal c5233M c5233S 1) c5233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5233tl c5233tr (by decide +kernel) c5233tl_closed c5233tr_closed
noncomputable def c5233 : VerifiedNonhalting4 := ⟨c5233M,
  GhostNGram.check_neverHalts c5233M c5233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5233t_closed)⟩
noncomputable def c5234M : Machine 4 := unpackMachine4 19010335337
noncomputable def c5234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcfd0fcbc33f0300f100c000c3030cfd
noncomputable def c5234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5234t⟩
theorem c5234t_closed : every (GhostNGram.checkLocal c5234M c5234S 1) c5234t.values = true := by
  decide +kernel
noncomputable def c5234 : VerifiedNonhalting4 := ⟨c5234M,
  GhostNGram.check_neverHalts c5234M c5234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5234t_closed)⟩
noncomputable def c5235M : Machine 4 := unpackMachine4 19010335477
noncomputable def c5235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0cfc3f33f7cfd00c3c3c03c7c32
noncomputable def c5235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5235t⟩
theorem c5235t_closed : every (GhostNGram.checkLocal c5235M c5235S 1) c5235t.values = true := by
  decide +kernel
noncomputable def c5235 : VerifiedNonhalting4 := ⟨c5235M,
  GhostNGram.check_neverHalts c5235M c5235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5235t_closed)⟩
noncomputable def c5236M : Machine 4 := unpackMachine4 19010335537
noncomputable def c5236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c5236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3333f7cfd0fcbc3f
noncomputable def c5236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5236tl c5236tr
noncomputable def c5236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5236t⟩
theorem c5236tl_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236tl.values = true := by
  decide +kernel
theorem c5236tr_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236tr.values = true := by
  decide +kernel
theorem c5236t_closed : every (GhostNGram.checkLocal c5236M c5236S 1) c5236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5236tl c5236tr (by decide +kernel) c5236tl_closed c5236tr_closed
noncomputable def c5236 : VerifiedNonhalting4 := ⟨c5236M,
  GhostNGram.check_neverHalts c5236M c5236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5236t_closed)⟩
noncomputable def c5237M : Machine 4 := unpackMachine4 19045551217
noncomputable def c5237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c5237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5237t⟩
theorem c5237t_closed : every (GhostNGram.checkLocal c5237M c5237S 1) c5237t.values = true := by
  decide +kernel
noncomputable def c5237 : VerifiedNonhalting4 := ⟨c5237M,
  GhostNGram.check_neverHalts c5237M c5237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5237t_closed)⟩
noncomputable def c5238M : Machine 4 := unpackMachine4 19010375237
noncomputable def c5238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f1c3303cc00c000c03333cc
noncomputable def c5238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcff2f3f43f2cfcbff2
noncomputable def c5238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5238tl c5238tr
noncomputable def c5238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5238t⟩
theorem c5238tl_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tl.values = true := by
  decide +kernel
theorem c5238tr_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238tr.values = true := by
  decide +kernel
theorem c5238t_closed : every (GhostNGram.checkLocal c5238M c5238S 1) c5238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5238tl c5238tr (by decide +kernel) c5238tl_closed c5238tr_closed
noncomputable def c5238 : VerifiedNonhalting4 := ⟨c5238M,
  GhostNGram.check_neverHalts c5238M c5238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5238t_closed)⟩
noncomputable def c5239M : Machine 4 := unpackMachine4 19010375257
noncomputable def c5239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c43f103f43cc3f30ff000c03f0ffc3fcc
noncomputable def c5239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffff43f20ff73fd3ff7c33
noncomputable def c5239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5239tl c5239tr
noncomputable def c5239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5239t⟩
theorem c5239tl_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239tl.values = true := by
  decide +kernel
theorem c5239tr_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239tr.values = true := by
  decide +kernel
theorem c5239t_closed : every (GhostNGram.checkLocal c5239M c5239S 1) c5239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5239tl c5239tr (by decide +kernel) c5239tl_closed c5239tr_closed
noncomputable def c5239 : VerifiedNonhalting4 := ⟨c5239M,
  GhostNGram.check_neverHalts c5239M c5239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5239t_closed)⟩
noncomputable def c5240M : Machine 4 := unpackMachine4 19010375297
noncomputable def c5240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133f7cfd3f33fcc00c03cccf300f1
noncomputable def c5240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f3fcbff2f0cfc3f
noncomputable def c5240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5240tl c5240tr
noncomputable def c5240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5240t⟩
theorem c5240tl_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tl.values = true := by
  decide +kernel
theorem c5240tr_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240tr.values = true := by
  decide +kernel
theorem c5240t_closed : every (GhostNGram.checkLocal c5240M c5240S 1) c5240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5240tl c5240tr (by decide +kernel) c5240tl_closed c5240tr_closed
noncomputable def c5240 : VerifiedNonhalting4 := ⟨c5240M,
  GhostNGram.check_neverHalts c5240M c5240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5240t_closed)⟩
noncomputable def c5241M : Machine 4 := unpackMachine4 19010375337
noncomputable def c5241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133f4fccfc303ccff33c0c0c3000c00c03303030f0c
noncomputable def c5241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cc3f23ff7ffdf0cfff3
noncomputable def c5241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5241tl c5241tr
noncomputable def c5241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5241t⟩
theorem c5241tl_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tl.values = true := by
  decide +kernel
theorem c5241tr_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241tr.values = true := by
  decide +kernel
theorem c5241t_closed : every (GhostNGram.checkLocal c5241M c5241S 1) c5241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5241tl c5241tr (by decide +kernel) c5241tl_closed c5241tr_closed
noncomputable def c5241 : VerifiedNonhalting4 := ⟨c5241M,
  GhostNGram.check_neverHalts c5241M c5241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5241t_closed)⟩
noncomputable def c5242M : Machine 4 := unpackMachine4 19010375357
noncomputable def c5242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f433d03c43f13cf7fcc0f30fcc333003003c00ccf330331
noncomputable def c5242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccffffcff33f3cc3f2fff40f2f0ccc3f
noncomputable def c5242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5242tl c5242tr
noncomputable def c5242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5242t⟩
theorem c5242tl_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242tl.values = true := by
  decide +kernel
theorem c5242tr_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242tr.values = true := by
  decide +kernel
theorem c5242t_closed : every (GhostNGram.checkLocal c5242M c5242S 1) c5242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5242tl c5242tr (by decide +kernel) c5242tl_closed c5242tr_closed
noncomputable def c5242 : VerifiedNonhalting4 := ⟨c5242M,
  GhostNGram.check_neverHalts c5242M c5242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5242t_closed)⟩
noncomputable def c5243M : Machine 4 := unpackMachine4 19010375397
noncomputable def c5243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcbc333ff7cfd0ff7ffd0fc7fcc03c43cc00c03f03f30cfd
noncomputable def c5243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3fccccf33fcc33f
noncomputable def c5243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5243tl c5243tr
noncomputable def c5243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5243t⟩
theorem c5243tl_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tl.values = true := by
  decide +kernel
theorem c5243tr_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243tr.values = true := by
  decide +kernel
theorem c5243t_closed : every (GhostNGram.checkLocal c5243M c5243S 1) c5243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5243tl c5243tr (by decide +kernel) c5243tl_closed c5243tr_closed
noncomputable def c5243 : VerifiedNonhalting4 := ⟨c5243M,
  GhostNGram.check_neverHalts c5243M c5243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5243t_closed)⟩
noncomputable def c5244M : Machine 4 := unpackMachine4 19010375437
noncomputable def c5244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5244t⟩
theorem c5244t_closed : every (GhostNGram.checkLocal c5244M c5244S 1) c5244t.values = true := by
  decide +kernel
noncomputable def c5244 : VerifiedNonhalting4 := ⟨c5244M,
  GhostNGram.check_neverHalts c5244M c5244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5244t_closed)⟩
noncomputable def c5245M : Machine 4 := unpackMachine4 19010375457
noncomputable def c5245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcfd0fcbc33fff00f100c03fc3ff0cfd
noncomputable def c5245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5245t⟩
theorem c5245t_closed : every (GhostNGram.checkLocal c5245M c5245S 1) c5245t.values = true := by
  decide +kernel
noncomputable def c5245 : VerifiedNonhalting4 := ⟨c5245M,
  GhostNGram.check_neverHalts c5245M c5245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5245t_closed)⟩
noncomputable def c5246M : Machine 4 := unpackMachine4 19010375497
noncomputable def c5246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc33f0fc0f133f4ffc00c03fcfff3cfd
noncomputable def c5246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5246t⟩
theorem c5246t_closed : every (GhostNGram.checkLocal c5246M c5246S 1) c5246t.values = true := by
  decide +kernel
noncomputable def c5246 : VerifiedNonhalting4 := ⟨c5246M,
  GhostNGram.check_neverHalts c5246M c5246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5246t_closed)⟩
noncomputable def c5247M : Machine 4 := unpackMachine4 19010375537
noncomputable def c5247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fcbc3333fccfd03c43f13ff00300fc03fcfff3cfd
noncomputable def c5247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5247t⟩
theorem c5247t_closed : every (GhostNGram.checkLocal c5247M c5247S 1) c5247t.values = true := by
  decide +kernel
noncomputable def c5247 : VerifiedNonhalting4 := ⟨c5247M,
  GhostNGram.check_neverHalts c5247M c5247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5247t_closed)⟩
noncomputable def c5248M : Machine 4 := unpackMachine4 19010375557
noncomputable def c5248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c03f00ff3ffc
noncomputable def c5248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c5248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5248tl c5248tr
noncomputable def c5248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5248t⟩
theorem c5248tl_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tl.values = true := by
  decide +kernel
theorem c5248tr_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248tr.values = true := by
  decide +kernel
theorem c5248t_closed : every (GhostNGram.checkLocal c5248M c5248S 1) c5248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5248tl c5248tr (by decide +kernel) c5248tl_closed c5248tr_closed
noncomputable def c5248 : VerifiedNonhalting4 := ⟨c5248M,
  GhostNGram.check_neverHalts c5248M c5248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5248t_closed)⟩
noncomputable def c5249M : Machine 4 := unpackMachine4 19010375597
noncomputable def c5249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f7ffc00c03fc3ff00f1
noncomputable def c5249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5249tl c5249tr
noncomputable def c5249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5249t⟩
theorem c5249tl_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tl.values = true := by
  decide +kernel
theorem c5249tr_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249tr.values = true := by
  decide +kernel
theorem c5249t_closed : every (GhostNGram.checkLocal c5249M c5249S 1) c5249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5249tl c5249tr (by decide +kernel) c5249tl_closed c5249tr_closed
noncomputable def c5249 : VerifiedNonhalting4 := ⟨c5249M,
  GhostNGram.check_neverHalts c5249M c5249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5249t_closed)⟩
noncomputable def c5250M : Machine 4 := unpackMachine4 19010383217
noncomputable def c5250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc3f2f0cccff3ff7cfd0ff43f100c00f133f7ffd
noncomputable def c5250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5250t⟩
theorem c5250t_closed : every (GhostNGram.checkLocal c5250M c5250S 1) c5250t.values = true := by
  decide +kernel
noncomputable def c5250 : VerifiedNonhalting4 := ⟨c5250M,
  GhostNGram.check_neverHalts c5250M c5250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5250t_closed)⟩
noncomputable def c5251M : Machine 4 := unpackMachine4 19010399217
noncomputable def c5251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f2f0cccfd00c00f1f3f7c3f
noncomputable def c5251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5251t⟩
theorem c5251t_closed : every (GhostNGram.checkLocal c5251M c5251S 1) c5251t.values = true := by
  decide +kernel
noncomputable def c5251 : VerifiedNonhalting4 := ⟨c5251M,
  GhostNGram.check_neverHalts c5251M c5251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5251t_closed)⟩
noncomputable def c5252M : Machine 4 := unpackMachine4 19077447257
noncomputable def c5252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc80f100c300c00c70f1
noncomputable def c5252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33ffc8ccef338c3f
noncomputable def c5252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5252tl c5252tr
noncomputable def c5252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5252t⟩
theorem c5252tl_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tl.values = true := by
  decide +kernel
theorem c5252tr_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252tr.values = true := by
  decide +kernel
theorem c5252t_closed : every (GhostNGram.checkLocal c5252M c5252S 1) c5252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5252tl c5252tr (by decide +kernel) c5252tl_closed c5252tr_closed
noncomputable def c5252 : VerifiedNonhalting4 := ⟨c5252M,
  GhostNGram.check_neverHalts c5252M c5252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5252t_closed)⟩
noncomputable def c5253M : Machine 4 := unpackMachine4 19077447457
noncomputable def c5253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfc8c3100c003cc0f00f1
noncomputable def c5253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcce033b0ce333bc33
noncomputable def c5253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5253tl c5253tr
noncomputable def c5253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5253t⟩
theorem c5253tl_closed : every (GhostNGram.checkLocal c5253M c5253S 1) c5253tl.values = true := by
  decide +kernel
theorem c5253tr_closed : every (GhostNGram.checkLocal c5253M c5253S 1) c5253tr.values = true := by
  decide +kernel
theorem c5253t_closed : every (GhostNGram.checkLocal c5253M c5253S 1) c5253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5253tl c5253tr (by decide +kernel) c5253tl_closed c5253tr_closed
noncomputable def c5253 : VerifiedNonhalting4 := ⟨c5253M,
  GhostNGram.check_neverHalts c5253M c5253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5253t_closed)⟩
noncomputable def c5254M : Machine 4 := unpackMachine4 19080655217
noncomputable def c5254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccccef33bc3f3fc83f2cfcb0f100c00f1c037ff2
noncomputable def c5254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5254t⟩
theorem c5254t_closed : every (GhostNGram.checkLocal c5254M c5254S 1) c5254t.values = true := by
  decide +kernel
noncomputable def c5254 : VerifiedNonhalting4 := ⟨c5254M,
  GhostNGram.check_neverHalts c5254M c5254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5254t_closed)⟩
noncomputable def c5255M : Machine 4 := unpackMachine4 19093447237
noncomputable def c5255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f20fc7f0c03c4ff10c303f0cfc00f000c0330c3c0f0c
noncomputable def c5255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fcccfcef3383ceff3bff3
noncomputable def c5255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5255tl c5255tr
noncomputable def c5255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5255t⟩
theorem c5255tl_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tl.values = true := by
  decide +kernel
theorem c5255tr_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255tr.values = true := by
  decide +kernel
theorem c5255t_closed : every (GhostNGram.checkLocal c5255M c5255S 1) c5255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5255tl c5255tr (by decide +kernel) c5255tl_closed c5255tr_closed
noncomputable def c5255 : VerifiedNonhalting4 := ⟨c5255M,
  GhostNGram.check_neverHalts c5255M c5255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5255t_closed)⟩
noncomputable def c5256M : Machine 4 := unpackMachine4 19093447257
noncomputable def c5256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff33bff2333bc330fc80f1c3c4f0c00c030cfc30ff2
noncomputable def c5256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5256t⟩
theorem c5256t_closed : every (GhostNGram.checkLocal c5256M c5256S 1) c5256t.values = true := by
  decide +kernel
noncomputable def c5256 : VerifiedNonhalting4 := ⟨c5256M,
  GhostNGram.check_neverHalts c5256M c5256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5256t_closed)⟩
noncomputable def c5257M : Machine 4 := unpackMachine4 19093447277
noncomputable def c5257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f103cb0f23c33f0c00c030ccc300f1
noncomputable def c5257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcce3fcbff2333bc33
noncomputable def c5257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5257tl c5257tr
noncomputable def c5257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5257t⟩
theorem c5257tl_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257tl.values = true := by
  decide +kernel
theorem c5257tr_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257tr.values = true := by
  decide +kernel
theorem c5257t_closed : every (GhostNGram.checkLocal c5257M c5257S 1) c5257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5257tl c5257tr (by decide +kernel) c5257tl_closed c5257tr_closed
noncomputable def c5257 : VerifiedNonhalting4 := ⟨c5257M,
  GhostNGram.check_neverHalts c5257M c5257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5257t_closed)⟩
noncomputable def c5258M : Machine 4 := unpackMachine4 19093447297
noncomputable def c5258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc0f3f33bc33c3cfff20fc8ff2fc300300c30f0c03c4cce
noncomputable def c5258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5258t⟩
theorem c5258t_closed : every (GhostNGram.checkLocal c5258M c5258S 1) c5258t.values = true := by
  decide +kernel
noncomputable def c5258 : VerifiedNonhalting4 := ⟨c5258M,
  GhostNGram.check_neverHalts c5258M c5258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5258t_closed)⟩
noncomputable def c5259M : Machine 4 := unpackMachine4 19093447337
noncomputable def c5259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33bf0c03c43f2f03030c00c000c3030f0c
noncomputable def c5259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff3ff3bc33fccfc3f
noncomputable def c5259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c5259tl c5259tr
noncomputable def c5259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5259t⟩
theorem c5259tl_closed : every (GhostNGram.checkLocal c5259M c5259S 1) c5259tl.values = true := by
  decide +kernel
theorem c5259tr_closed : every (GhostNGram.checkLocal c5259M c5259S 1) c5259tr.values = true := by
  decide +kernel
theorem c5259t_closed : every (GhostNGram.checkLocal c5259M c5259S 1) c5259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c5259tl c5259tr (by decide +kernel) c5259tl_closed c5259tr_closed
noncomputable def c5259 : VerifiedNonhalting4 := ⟨c5259M,
  GhostNGram.check_neverHalts c5259M c5259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5259t_closed)⟩
noncomputable def c5260M : Machine 4 := unpackMachine4 19093447377
noncomputable def c5260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce303bc0e0fc80f100c800e3c33c0c0c3000c00c03303033f0c
noncomputable def c5260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccfc333ccffcef338fce30cfcf3
noncomputable def c5260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5260tl c5260tr
noncomputable def c5260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5260t⟩
theorem c5260tl_closed : every (GhostNGram.checkLocal c5260M c5260S 1) c5260tl.values = true := by
  decide +kernel
theorem c5260tr_closed : every (GhostNGram.checkLocal c5260M c5260S 1) c5260tr.values = true := by
  decide +kernel
theorem c5260t_closed : every (GhostNGram.checkLocal c5260M c5260S 1) c5260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5260tl c5260tr (by decide +kernel) c5260tl_closed c5260tr_closed
noncomputable def c5260 : VerifiedNonhalting4 := ⟨c5260M,
  GhostNGram.check_neverHalts c5260M c5260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5260t_closed)⟩
noncomputable def c5261M : Machine 4 := unpackMachine4 19093447397
noncomputable def c5261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38033f3380ce3338fce03cbf0c03c430c00c03303c303f2
noncomputable def c5261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffff300fff33f0ccf33f3cfc3f
noncomputable def c5261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c5261tl c5261tr
noncomputable def c5261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5261t⟩
theorem c5261tl_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tl.values = true := by
  decide +kernel
theorem c5261tr_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261tr.values = true := by
  decide +kernel
theorem c5261t_closed : every (GhostNGram.checkLocal c5261M c5261S 1) c5261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c5261tl c5261tr (by decide +kernel) c5261tl_closed c5261tr_closed
noncomputable def c5261 : VerifiedNonhalting4 := ⟨c5261M,
  GhostNGram.check_neverHalts c5261M c5261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5261t_closed)⟩
noncomputable def c5262M : Machine 4 := unpackMachine4 19093447457
noncomputable def c5262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef33bff1f3c4ff10fcbf3c03c433c00c03303cf0cf1
noncomputable def c5262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffcfc333f3bfcefccfc3f
noncomputable def c5262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5262tl c5262tr
noncomputable def c5262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5262t⟩
theorem c5262tl_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tl.values = true := by
  decide +kernel
theorem c5262tr_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262tr.values = true := by
  decide +kernel
theorem c5262t_closed : every (GhostNGram.checkLocal c5262M c5262S 1) c5262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5262tl c5262tr (by decide +kernel) c5262tl_closed c5262tr_closed
noncomputable def c5262 : VerifiedNonhalting4 := ⟨c5262M,
  GhostNGram.check_neverHalts c5262M c5262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5262t_closed)⟩
noncomputable def c5263M : Machine 4 := unpackMachine4 19093447477
noncomputable def c5263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcce0fc8ccef0cc0f133c8f3c00c033cfcf3cf2
noncomputable def c5263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5263t⟩
theorem c5263t_closed : every (GhostNGram.checkLocal c5263M c5263S 1) c5263t.values = true := by
  decide +kernel
noncomputable def c5263 : VerifiedNonhalting4 := ⟨c5263M,
  GhostNGram.check_neverHalts c5263M c5263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5263t_closed)⟩
noncomputable def c5264M : Machine 4 := unpackMachine4 19093447497
noncomputable def c5264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfce333bcce0f3bf3c03c433c00c03303cf03f2
noncomputable def c5264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c5264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5264tl c5264tr
noncomputable def c5264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5264t⟩
theorem c5264tl_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264tl.values = true := by
  decide +kernel
theorem c5264tr_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264tr.values = true := by
  decide +kernel
theorem c5264t_closed : every (GhostNGram.checkLocal c5264M c5264S 1) c5264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5264tl c5264tr (by decide +kernel) c5264tl_closed c5264tr_closed
noncomputable def c5264 : VerifiedNonhalting4 := ⟨c5264M,
  GhostNGram.check_neverHalts c5264M c5264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5264t_closed)⟩
noncomputable def c5265M : Machine 4 := unpackMachine4 19093447537
noncomputable def c5265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c5265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fcccfce333bcceff3bff3
noncomputable def c5265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5265tl c5265tr
noncomputable def c5265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5265t⟩
theorem c5265tl_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tl.values = true := by
  decide +kernel
theorem c5265tr_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265tr.values = true := by
  decide +kernel
theorem c5265t_closed : every (GhostNGram.checkLocal c5265M c5265S 1) c5265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5265tl c5265tr (by decide +kernel) c5265tl_closed c5265tr_closed
noncomputable def c5265 : VerifiedNonhalting4 := ⟨c5265M,
  GhostNGram.check_neverHalts c5265M c5265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5265t_closed)⟩
noncomputable def c5266M : Machine 4 := unpackMachine4 19093447577
noncomputable def c5266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338fce0fc80ce333bf3c03c433c00c03303cf00f2
noncomputable def c5266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0ffcf3f0cff33ffccf3f
noncomputable def c5266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c5266tl c5266tr
noncomputable def c5266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5266t⟩
theorem c5266tl_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tl.values = true := by
  decide +kernel
theorem c5266tr_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266tr.values = true := by
  decide +kernel
theorem c5266t_closed : every (GhostNGram.checkLocal c5266M c5266S 1) c5266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c5266tl c5266tr (by decide +kernel) c5266tl_closed c5266tr_closed
noncomputable def c5266 : VerifiedNonhalting4 := ⟨c5266M,
  GhostNGram.check_neverHalts c5266M c5266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5266t_closed)⟩
noncomputable def c5267M : Machine 4 := unpackMachine4 19093447597
noncomputable def c5267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cff33f338fceff380f10fc8f3c00c033cfcf0cce
noncomputable def c5267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcfff0fcf3ff3cfff330fff3f
noncomputable def c5267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c5267tl c5267tr
noncomputable def c5267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5267t⟩
theorem c5267tl_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267tl.values = true := by
  decide +kernel
theorem c5267tr_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267tr.values = true := by
  decide +kernel
theorem c5267t_closed : every (GhostNGram.checkLocal c5267M c5267S 1) c5267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c5267tl c5267tr (by decide +kernel) c5267tl_closed c5267tr_closed
noncomputable def c5267 : VerifiedNonhalting4 := ⟨c5267M,
  GhostNGram.check_neverHalts c5267M c5267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5267t_closed)⟩
noncomputable def c5268M : Machine 4 := unpackMachine4 19109447257
noncomputable def c5268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff33fbcfef0cccf2f3cb03100c3c0c03c43f2
noncomputable def c5268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5268t⟩
theorem c5268t_closed : every (GhostNGram.checkLocal c5268M c5268S 1) c5268t.values = true := by
  decide +kernel
noncomputable def c5268 : VerifiedNonhalting4 := ⟨c5268M,
  GhostNGram.check_neverHalts c5268M c5268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5268t_closed)⟩
noncomputable def c5269M : Machine 4 := unpackMachine4 19109447277
noncomputable def c5269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c0c83f2cfc80f100c0c0cf0330f1
noncomputable def c5269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffcfe03fb0fe33f8c33
noncomputable def c5269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5269tl c5269tr
noncomputable def c5269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5269t⟩
theorem c5269tl_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269tl.values = true := by
  decide +kernel
theorem c5269tr_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269tr.values = true := by
  decide +kernel
theorem c5269t_closed : every (GhostNGram.checkLocal c5269M c5269S 1) c5269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5269tl c5269tr (by decide +kernel) c5269tl_closed c5269tr_closed
noncomputable def c5269 : VerifiedNonhalting4 := ⟨c5269M,
  GhostNGram.check_neverHalts c5269M c5269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5269t_closed)⟩
noncomputable def c5270M : Machine 4 := unpackMachine4 19109447337
noncomputable def c5270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc33f0300f100c000c30303f2
noncomputable def c5270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5270t⟩
theorem c5270t_closed : every (GhostNGram.checkLocal c5270M c5270S 1) c5270t.values = true := by
  decide +kernel
noncomputable def c5270 : VerifiedNonhalting4 := ⟨c5270M,
  GhostNGram.check_neverHalts c5270M c5270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5270t_closed)⟩
noncomputable def c5271M : Machine 4 := unpackMachine4 19109447457
noncomputable def c5271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c5271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5271t⟩
theorem c5271t_closed : every (GhostNGram.checkLocal c5271M c5271S 1) c5271t.values = true := by
  decide +kernel
noncomputable def c5271 : VerifiedNonhalting4 := ⟨c5271M,
  GhostNGram.check_neverHalts c5271M c5271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5271t_closed)⟩
noncomputable def c5272M : Machine 4 := unpackMachine4 19109447477
noncomputable def c5272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3ff0c83f200c3c3c03c4cfe
noncomputable def c5272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5272t⟩
theorem c5272t_closed : every (GhostNGram.checkLocal c5272M c5272S 1) c5272t.values = true := by
  decide +kernel
noncomputable def c5272 : VerifiedNonhalting4 := ⟨c5272M,
  GhostNGram.check_neverHalts c5272M c5272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5272t_closed)⟩
noncomputable def c5273M : Machine 4 := unpackMachine4 19109447537
noncomputable def c5273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c5273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330fc8cfef3fbc3f
noncomputable def c5273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5273tl c5273tr
noncomputable def c5273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5273t⟩
theorem c5273tl_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273tl.values = true := by
  decide +kernel
theorem c5273tr_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273tr.values = true := by
  decide +kernel
theorem c5273t_closed : every (GhostNGram.checkLocal c5273M c5273S 1) c5273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5273tl c5273tr (by decide +kernel) c5273tl_closed c5273tr_closed
noncomputable def c5273 : VerifiedNonhalting4 := ⟨c5273M,
  GhostNGram.check_neverHalts c5273M c5273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5273t_closed)⟩
noncomputable def c5274M : Machine 4 := unpackMachine4 19125447237
noncomputable def c5274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f1c3303cc00c000c03333cc
noncomputable def c5274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fccfecfc8ff2ffcbcfe
noncomputable def c5274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5274tl c5274tr
noncomputable def c5274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5274t⟩
theorem c5274tl_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274tl.values = true := by
  decide +kernel
theorem c5274tr_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274tr.values = true := by
  decide +kernel
theorem c5274t_closed : every (GhostNGram.checkLocal c5274M c5274S 1) c5274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5274tl c5274tr (by decide +kernel) c5274tl_closed c5274tr_closed
noncomputable def c5274 : VerifiedNonhalting4 := ⟨c5274M,
  GhostNGram.check_neverHalts c5274M c5274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5274t_closed)⟩
noncomputable def c5275M : Machine 4 := unpackMachine4 19125447297
noncomputable def c5275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f23f33fcc00c03cccf300f1
noncomputable def c5275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33fbcfef0cfc3f
noncomputable def c5275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5275tl c5275tr
noncomputable def c5275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5275t⟩
theorem c5275tl_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tl.values = true := by
  decide +kernel
theorem c5275tr_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275tr.values = true := by
  decide +kernel
theorem c5275t_closed : every (GhostNGram.checkLocal c5275M c5275S 1) c5275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5275tl c5275tr (by decide +kernel) c5275tl_closed c5275tr_closed
noncomputable def c5275 : VerifiedNonhalting4 := ⟨c5275M,
  GhostNGram.check_neverHalts c5275M c5275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5275t_closed)⟩
noncomputable def c5276M : Machine 4 := unpackMachine4 19125447337
noncomputable def c5276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc8fccfc303ccff33c0c0c3000c00c03303030f0c
noncomputable def c5276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cfffef3f8ffef0cfff3
noncomputable def c5276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5276tl c5276tr
noncomputable def c5276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5276t⟩
theorem c5276tl_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276tl.values = true := by
  decide +kernel
theorem c5276tr_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276tr.values = true := by
  decide +kernel
theorem c5276t_closed : every (GhostNGram.checkLocal c5276M c5276S 1) c5276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5276tl c5276tr (by decide +kernel) c5276tl_closed c5276tr_closed
noncomputable def c5276 : VerifiedNonhalting4 := ⟨c5276M,
  GhostNGram.check_neverHalts c5276M c5276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5276t_closed)⟩
noncomputable def c5277M : Machine 4 := unpackMachine4 19125447377
noncomputable def c5277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf833203c43f10fc8fccf3303cc033003003c03f03333fcc
noncomputable def c5277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf3fccccf3fffbcfe0ff8ffef0ccff3
noncomputable def c5277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5277tl c5277tr
noncomputable def c5277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5277t⟩
theorem c5277tl_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tl.values = true := by
  decide +kernel
theorem c5277tr_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277tr.values = true := by
  decide +kernel
theorem c5277t_closed : every (GhostNGram.checkLocal c5277M c5277S 1) c5277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5277tl c5277tr (by decide +kernel) c5277tl_closed c5277tr_closed
noncomputable def c5277 : VerifiedNonhalting4 := ⟨c5277M,
  GhostNGram.check_neverHalts c5277M c5277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5277t_closed)⟩
noncomputable def c5278M : Machine 4 := unpackMachine4 19125447397
noncomputable def c5278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3f83f233f83fe0fc7fcc03c43cc00c03f03f300f2
noncomputable def c5278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0ffff330ffcf3fccccf33fcc33f
noncomputable def c5278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c5278tl c5278tr
noncomputable def c5278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5278t⟩
theorem c5278tl_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278tl.values = true := by
  decide +kernel
theorem c5278tr_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278tr.values = true := by
  decide +kernel
theorem c5278t_closed : every (GhostNGram.checkLocal c5278M c5278S 1) c5278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c5278tl c5278tr (by decide +kernel) c5278tl_closed c5278tr_closed
noncomputable def c5278 : VerifiedNonhalting4 := ⟨c5278M,
  GhostNGram.check_neverHalts c5278M c5278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5278t_closed)⟩
noncomputable def c5279M : Machine 4 := unpackMachine4 19125447477
noncomputable def c5279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc33fff00f100c03fc3ff03f2
noncomputable def c5279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5279t⟩
theorem c5279t_closed : every (GhostNGram.checkLocal c5279M c5279S 1) c5279t.values = true := by
  decide +kernel
noncomputable def c5279 : VerifiedNonhalting4 := ⟨c5279M,
  GhostNGram.check_neverHalts c5279M c5279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5279t_closed)⟩
noncomputable def c5280M : Machine 4 := unpackMachine4 19125447497
noncomputable def c5280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3fbc33f0fc0f10fc8ffc00c03fcfff0cfe
noncomputable def c5280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5280t⟩
theorem c5280t_closed : every (GhostNGram.checkLocal c5280M c5280S 1) c5280t.values = true := by
  decide +kernel
noncomputable def c5280 : VerifiedNonhalting4 := ⟨c5280M,
  GhostNGram.check_neverHalts c5280M c5280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5280t_closed)⟩
noncomputable def c5281M : Machine 4 := unpackMachine4 19125447537
noncomputable def c5281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff3fbc3333fc3f203c43f13ff00300fc03fcfff0cfe
noncomputable def c5281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5281t⟩
theorem c5281t_closed : every (GhostNGram.checkLocal c5281M c5281S 1) c5281t.values = true := by
  decide +kernel
noncomputable def c5281 : VerifiedNonhalting4 := ⟨c5281M,
  GhostNGram.check_neverHalts c5281M c5281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5281t_closed)⟩
noncomputable def c5282M : Machine 4 := unpackMachine4 19125447577
noncomputable def c5282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43f10fc8ffc00c03f00ff3ffc
noncomputable def c5282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c5282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5282tl c5282tr
noncomputable def c5282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5282t⟩
theorem c5282tl_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tl.values = true := by
  decide +kernel
theorem c5282tr_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282tr.values = true := by
  decide +kernel
theorem c5282t_closed : every (GhostNGram.checkLocal c5282M c5282S 1) c5282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5282tl c5282tr (by decide +kernel) c5282tl_closed c5282tr_closed
noncomputable def c5282 : VerifiedNonhalting4 := ⟨c5282M,
  GhostNGram.check_neverHalts c5282M c5282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5282t_closed)⟩
noncomputable def c5283M : Machine 4 := unpackMachine4 19125447597
noncomputable def c5283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3ffcfe0fc8cfefff00300ff0ffc03c7c33
noncomputable def c5283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5283t⟩
theorem c5283t_closed : every (GhostNGram.checkLocal c5283M c5283S 1) c5283t.values = true := by
  decide +kernel
noncomputable def c5283 : VerifiedNonhalting4 := ⟨c5283M,
  GhostNGram.check_neverHalts c5283M c5283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5283t_closed)⟩
noncomputable def c5284M : Machine 4 := unpackMachine4 20485471257
noncomputable def c5284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c40300f300cd
noncomputable def c5284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5284t⟩
theorem c5284t_closed : every (GhostNGram.checkLocal c5284M c5284S 1) c5284t.values = true := by
  decide +kernel
noncomputable def c5284 : VerifiedNonhalting4 := ⟨c5284M,
  GhostNGram.check_neverHalts c5284M c5284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5284t_closed)⟩
noncomputable def c5285M : Machine 4 := unpackMachine4 20501471257
noncomputable def c5285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c40300f300cd
noncomputable def c5285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5285t⟩
theorem c5285t_closed : every (GhostNGram.checkLocal c5285M c5285S 1) c5285t.values = true := by
  decide +kernel
noncomputable def c5285 : VerifiedNonhalting4 := ⟨c5285M,
  GhostNGram.check_neverHalts c5285M c5285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5285t_closed)⟩
noncomputable def c5286M : Machine 4 := unpackMachine4 20517471257
noncomputable def c5286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f200f80f100c0c300f300cd
noncomputable def c5286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5286t⟩
theorem c5286t_closed : every (GhostNGram.checkLocal c5286M c5286S 1) c5286t.values = true := by
  decide +kernel
noncomputable def c5286 : VerifiedNonhalting4 := ⟨c5286M,
  GhostNGram.check_neverHalts c5286M c5286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5286t_closed)⟩
noncomputable def c5287M : Machine 4 := unpackMachine4 20533471257
noncomputable def c5287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03f83f200f83fe03340f10fc43f000c00f00f303cd
noncomputable def c5287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5287t⟩
theorem c5287t_closed : every (GhostNGram.checkLocal c5287M c5287S 1) c5287t.values = true := by
  decide +kernel
noncomputable def c5287 : VerifiedNonhalting4 := ⟨c5287M,
  GhostNGram.check_neverHalts c5287M c5287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5287t_closed)⟩
noncomputable def c5288M : Machine 4 := unpackMachine4 20536671257
noncomputable def c5288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803e03c40300f300cd
noncomputable def c5288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5288t⟩
theorem c5288t_closed : every (GhostNGram.checkLocal c5288M c5288S 1) c5288t.values = true := by
  decide +kernel
noncomputable def c5288 : VerifiedNonhalting4 := ⟨c5288M,
  GhostNGram.check_neverHalts c5288M c5288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5288t_closed)⟩
noncomputable def c5289M : Machine 4 := unpackMachine4 20482279257
noncomputable def c5289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f200fccff03340f10fc43f000c00f00f303cd
noncomputable def c5289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5289t⟩
theorem c5289t_closed : every (GhostNGram.checkLocal c5289M c5289S 1) c5289t.values = true := by
  decide +kernel
noncomputable def c5289 : VerifiedNonhalting4 := ⟨c5289M,
  GhostNGram.check_neverHalts c5289M c5289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5289t_closed)⟩
noncomputable def c5290M : Machine 4 := unpackMachine4 20738311257
noncomputable def c5290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc33203343cd0f3003033c0ff003c43f2
noncomputable def c5290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5290t⟩
theorem c5290t_closed : every (GhostNGram.checkLocal c5290M c5290S 1) c5290t.values = true := by
  decide +kernel
noncomputable def c5290 : VerifiedNonhalting4 := ⟨c5290M,
  GhostNGram.check_neverHalts c5290M c5290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5290t_closed)⟩
noncomputable def c5291M : Machine 4 := unpackMachine4 20674319257
noncomputable def c5291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80cdc3c400dc3373cc3f330cc00c00cc0f300f1
noncomputable def c5291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcf030c0f30330fc003c00f3f2c3c83f23fc8c03
noncomputable def c5291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5291tl c5291tr
noncomputable def c5291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5291t⟩
theorem c5291tl_closed : every (GhostNGram.checkLocal c5291M c5291S 1) c5291tl.values = true := by
  decide +kernel
theorem c5291tr_closed : every (GhostNGram.checkLocal c5291M c5291S 1) c5291tr.values = true := by
  decide +kernel
theorem c5291t_closed : every (GhostNGram.checkLocal c5291M c5291S 1) c5291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5291tl c5291tr (by decide +kernel) c5291tl_closed c5291tr_closed
noncomputable def c5291 : VerifiedNonhalting4 := ⟨c5291M,
  GhostNGram.check_neverHalts c5291M c5291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5291t_closed)⟩
noncomputable def c5292M : Machine 4 := unpackMachine4 21314319257
noncomputable def c5292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ccfc3f30cccf20fcbc3303340f1c037ccc00c0ccc0f33c32
noncomputable def c5292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5292t⟩
theorem c5292t_closed : every (GhostNGram.checkLocal c5292M c5292S 1) c5292t.values = true := by
  decide +kernel
noncomputable def c5292 : VerifiedNonhalting4 := ⟨c5292M,
  GhostNGram.check_neverHalts c5292M c5292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5292t_closed)⟩
noncomputable def c5293M : Machine 4 := unpackMachine4 20543143257
noncomputable def c5293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2db48000281da6059d61b1308167586c842059d61b000016755d800000000600000006fb1c000155bec72db4967586c
noncomputable def c5293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d3aaf6f416d96754ad002c000f6f53bc80006950000000ca040004eab28105b600012361bc8000695
noncomputable def c5293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3819970757249) c5293tll c5293tlr
noncomputable def c5293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15594e0a10800b3dd500000194e0b69800b3dd54c36001733610d8005ccdb6d202cf75530800b3dd5
noncomputable def c5293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c02cebbd30d80b3ae7843602ceb9c003ceab7974ef200166da1bc80059b6000e000de5f69d80b3ae7
noncomputable def c5293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98113182118) c5293trl c5293trr
noncomputable def c5293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3753130351821) c5293tl c5293tr
noncomputable def c5293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb3a80b39d5600140018000), (unpackWindows 12 3 5 0x5b7086d30ded3b86f29de400b42104c21b4c2db48000), c5293t⟩
theorem c5293tll_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293tll.values = true := by
  decide +kernel
theorem c5293tlr_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293tlr.values = true := by
  decide +kernel
theorem c5293tl_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3819970757249) c5293tll c5293tlr (by decide +kernel) c5293tll_closed c5293tlr_closed
theorem c5293trl_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293trl.values = true := by
  decide +kernel
theorem c5293trr_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293trr.values = true := by
  decide +kernel
theorem c5293tr_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98113182118) c5293trl c5293trr (by decide +kernel) c5293trl_closed c5293trr_closed
theorem c5293t_closed : every (GhostNGram.checkLocal c5293M c5293S 2) c5293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3753130351821) c5293tl c5293tr (by decide +kernel) c5293tl_closed c5293tr_closed
noncomputable def c5293 : VerifiedNonhalting4 := ⟨c5293M,
  GhostNGram.check_neverHalts c5293M c5293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5293t_closed)⟩
noncomputable def c5294M : Machine 4 := unpackMachine4 20511151257
noncomputable def c5294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33f33fcfce3c38cce00fc3f203f43fd03c403003c03cc0fc4c0e
noncomputable def c5294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5294t⟩
theorem c5294t_closed : every (GhostNGram.checkLocal c5294M c5294S 1) c5294t.values = true := by
  decide +kernel
noncomputable def c5294 : VerifiedNonhalting4 := ⟨c5294M,
  GhostNGram.check_neverHalts c5294M c5294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5294t_closed)⟩
noncomputable def c5295M : Machine 4 := unpackMachine4 20517551257
noncomputable def c5295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33ffcfd0fc8c3e03c40fd00c3c300f30cfd
noncomputable def c5295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5295t⟩
theorem c5295t_closed : every (GhostNGram.checkLocal c5295M c5295S 1) c5295t.values = true := by
  decide +kernel
noncomputable def c5295 : VerifiedNonhalting4 := ⟨c5295M,
  GhostNGram.check_neverHalts c5295M c5295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5295t_closed)⟩
noncomputable def c5296M : Machine 4 := unpackMachine4 20536751257
noncomputable def c5296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c40300f300fd
noncomputable def c5296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5296t⟩
theorem c5296t_closed : every (GhostNGram.checkLocal c5296M c5296S 1) c5296t.values = true := by
  decide +kernel
noncomputable def c5296 : VerifiedNonhalting4 := ⟨c5296M,
  GhostNGram.check_neverHalts c5296M c5296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5296t_closed)⟩
noncomputable def c5297M : Machine 4 := unpackMachine4 20539951257
noncomputable def c5297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f80fd00c03cc03c43f2
noncomputable def c5297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5297t⟩
theorem c5297t_closed : every (GhostNGram.checkLocal c5297M c5297S 1) c5297t.values = true := by
  decide +kernel
noncomputable def c5297 : VerifiedNonhalting4 := ⟨c5297M,
  GhostNGram.check_neverHalts c5297M c5297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5297t_closed)⟩
noncomputable def c5298M : Machine 4 := unpackMachine4 20543151257
noncomputable def c5298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8c3e33f80ff0ff43f103f43cc00c03f003c43f2
noncomputable def c5298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5298t⟩
theorem c5298t_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298t.values = true := by
  decide +kernel
noncomputable def c5298 : VerifiedNonhalting4 := ⟨c5298M,
  GhostNGram.check_neverHalts c5298M c5298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5298t_closed)⟩
noncomputable def c5299M : Machine 4 := unpackMachine4 20674359257
noncomputable def c5299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300f1c3c43cc00c00ccc3333cc
noncomputable def c5299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33ff3f2c3f70320fc8ff2
noncomputable def c5299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5299tl c5299tr
noncomputable def c5299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5299t⟩
theorem c5299tl_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299tl.values = true := by
  decide +kernel
theorem c5299tr_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299tr.values = true := by
  decide +kernel
theorem c5299t_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5299tl c5299tr (by decide +kernel) c5299tl_closed c5299tr_closed
noncomputable def c5299 : VerifiedNonhalting4 := ⟨c5299M,
  GhostNGram.check_neverHalts c5299M c5299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5299t_closed)⟩
noncomputable def c5300M : Machine 4 := unpackMachine4 20738359257
noncomputable def c5300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403d0f333cc00c00ccc330fcc
noncomputable def c5300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33fc0030fcb3f23fcb003
noncomputable def c5300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5300tl c5300tr
noncomputable def c5300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5300t⟩
theorem c5300tl_closed : every (GhostNGram.checkLocal c5300M c5300S 1) c5300tl.values = true := by
  decide +kernel
theorem c5300tr_closed : every (GhostNGram.checkLocal c5300M c5300S 1) c5300tr.values = true := by
  decide +kernel
theorem c5300t_closed : every (GhostNGram.checkLocal c5300M c5300S 1) c5300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5300tl c5300tr (by decide +kernel) c5300tl_closed c5300tr_closed
noncomputable def c5300 : VerifiedNonhalting4 := ⟨c5300M,
  GhostNGram.check_neverHalts c5300M c5300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5300t_closed)⟩
noncomputable def c5301M : Machine 4 := unpackMachine4 21314359257
noncomputable def c5301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc8c33f0cc03d03f43cc00c00cc03c7c32
noncomputable def c5301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5301t⟩
theorem c5301t_closed : every (GhostNGram.checkLocal c5301M c5301S 1) c5301t.values = true := by
  decide +kernel
noncomputable def c5301 : VerifiedNonhalting4 := ⟨c5301M,
  GhostNGram.check_neverHalts c5301M c5301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5301t_closed)⟩
noncomputable def c5302M : Machine 4 := unpackMachine4 20613447277
noncomputable def c5302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03103c70f10f333cc00c000c3330fcc
noncomputable def c5302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f0fccffc0380ce0fcb3f23fcb0ce
noncomputable def c5302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5302tl c5302tr
noncomputable def c5302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5302t⟩
theorem c5302tl_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tl.values = true := by
  decide +kernel
theorem c5302tr_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tr.values = true := by
  decide +kernel
theorem c5302t_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5302tl c5302tr (by decide +kernel) c5302tl_closed c5302tr_closed
noncomputable def c5302 : VerifiedNonhalting4 := ⟨c5302M,
  GhostNGram.check_neverHalts c5302M c5302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5302t_closed)⟩
noncomputable def c5303M : Machine 4 := unpackMachine4 20741447277
noncomputable def c5303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f100cb3cc00c000c0f30fcc
noncomputable def c5303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc0033fc80cec33b003
noncomputable def c5303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5303tl c5303tr
noncomputable def c5303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5303t⟩
theorem c5303tl_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tl.values = true := by
  decide +kernel
theorem c5303tr_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tr.values = true := by
  decide +kernel
theorem c5303t_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5303tl c5303tr (by decide +kernel) c5303tl_closed c5303tr_closed
noncomputable def c5303 : VerifiedNonhalting4 := ⟨c5303M,
  GhostNGram.check_neverHalts c5303M c5303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5303t_closed)⟩
noncomputable def c5304M : Machine 4 := unpackMachine4 21253447277
noncomputable def c5304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33c3103c43cc00c000cc0333cc
noncomputable def c5304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3338c3333fc0ce0fcb3f23fcb0ce
noncomputable def c5304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5304tl c5304tr
noncomputable def c5304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5304t⟩
theorem c5304tl_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304tl.values = true := by
  decide +kernel
theorem c5304tr_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304tr.values = true := by
  decide +kernel
theorem c5304t_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5304tl c5304tr (by decide +kernel) c5304tl_closed c5304tr_closed
noncomputable def c5304 : VerifiedNonhalting4 := ⟨c5304M,
  GhostNGram.check_neverHalts c5304M c5304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5304t_closed)⟩
noncomputable def c5305M : Machine 4 := unpackMachine4 20488655277
noncomputable def c5305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc80ce03c40300f3000d
noncomputable def c5305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5305t⟩
theorem c5305t_closed : every (GhostNGram.checkLocal c5305M c5305S 1) c5305t.values = true := by
  decide +kernel
noncomputable def c5305 : VerifiedNonhalting4 := ⟨c5305M,
  GhostNGram.check_neverHalts c5305M c5305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5305t_closed)⟩
noncomputable def c5306M : Machine 4 := unpackMachine4 20619847277
noncomputable def c5306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1c3c4032cf30fcc00c0ccc0f33031
noncomputable def c5306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f0fccffc0380cecfc8ff2003b0ce
noncomputable def c5306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5306tl c5306tr
noncomputable def c5306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5306t⟩
theorem c5306tl_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306tl.values = true := by
  decide +kernel
theorem c5306tr_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306tr.values = true := by
  decide +kernel
theorem c5306t_closed : every (GhostNGram.checkLocal c5306M c5306S 1) c5306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5306tl c5306tr (by decide +kernel) c5306tl_closed c5306tr_closed
noncomputable def c5306 : VerifiedNonhalting4 := ⟨c5306M,
  GhostNGram.check_neverHalts c5306M c5306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5306t_closed)⟩
noncomputable def c5307M : Machine 4 := unpackMachine4 20747847277
noncomputable def c5307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c40320fc8fcc00c03cccf300f1
noncomputable def c5307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc00300380cec33b003
noncomputable def c5307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5307tl c5307tr
noncomputable def c5307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5307t⟩
theorem c5307tl_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307tl.values = true := by
  decide +kernel
theorem c5307tr_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307tr.values = true := by
  decide +kernel
theorem c5307t_closed : every (GhostNGram.checkLocal c5307M c5307S 1) c5307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5307tl c5307tr (by decide +kernel) c5307tl_closed c5307tr_closed
noncomputable def c5307 : VerifiedNonhalting4 := ⟨c5307M,
  GhostNGram.check_neverHalts c5307M c5307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5307t_closed)⟩
noncomputable def c5308M : Machine 4 := unpackMachine4 21259847277
noncomputable def c5308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f100c8fcc00c03cccf33c31
noncomputable def c5308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3338c3333fc0ce3fc800ec03b0ce
noncomputable def c5308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5308tl c5308tr
noncomputable def c5308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5308t⟩
theorem c5308tl_closed : every (GhostNGram.checkLocal c5308M c5308S 1) c5308tl.values = true := by
  decide +kernel
theorem c5308tr_closed : every (GhostNGram.checkLocal c5308M c5308S 1) c5308tr.values = true := by
  decide +kernel
theorem c5308t_closed : every (GhostNGram.checkLocal c5308M c5308S 1) c5308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5308tl c5308tr (by decide +kernel) c5308tl_closed c5308tr_closed
noncomputable def c5308 : VerifiedNonhalting4 := ⟨c5308M,
  GhostNGram.check_neverHalts c5308M c5308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5308t_closed)⟩
noncomputable def c5309M : Machine 4 := unpackMachine4 20495047277
noncomputable def c5309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3ce00fccff0fc80f10fc43f000c00f00f300ce
noncomputable def c5309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5309t⟩
theorem c5309t_closed : every (GhostNGram.checkLocal c5309M c5309S 1) c5309t.values = true := by
  decide +kernel
noncomputable def c5309 : VerifiedNonhalting4 := ⟨c5309M,
  GhostNGram.check_neverHalts c5309M c5309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5309t_closed)⟩
noncomputable def c5310M : Machine 4 := unpackMachine4 21343047277
noncomputable def c5310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ccfc3f30cf00e033bc3333c80f1f0cbccc00c0ccc0f303f2
noncomputable def c5310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5310t⟩
theorem c5310t_closed : every (GhostNGram.checkLocal c5310M c5310S 1) c5310t.values = true := by
  decide +kernel
noncomputable def c5310 : VerifiedNonhalting4 := ⟨c5310M,
  GhostNGram.check_neverHalts c5310M c5310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5310t_closed)⟩
noncomputable def c5311M : Machine 4 := unpackMachine4 20709447277
noncomputable def c5311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fc0fecfc8ff2c3fb03203c70f1cf3003030303cc3f303f2
noncomputable def c5311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5311t⟩
theorem c5311t_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311t.values = true := by
  decide +kernel
noncomputable def c5311 : VerifiedNonhalting4 := ⟨c5311M,
  GhostNGram.check_neverHalts c5311M c5311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5311t_closed)⟩
noncomputable def c5312M : Machine 4 := unpackMachine4 20773447277
noncomputable def c5312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f1c0cb3cc00c0c0c0f30fcc
noncomputable def c5312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc0033fc80fec3fb003
noncomputable def c5312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5312tl c5312tr
noncomputable def c5312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5312t⟩
theorem c5312tl_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312tl.values = true := by
  decide +kernel
theorem c5312tr_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312tr.values = true := by
  decide +kernel
theorem c5312t_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5312tl c5312tr (by decide +kernel) c5312tl_closed c5312tr_closed
noncomputable def c5312 : VerifiedNonhalting4 := ⟨c5312M,
  GhostNGram.check_neverHalts c5312M c5312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5312t_closed)⟩
noncomputable def c5313M : Machine 4 := unpackMachine4 20901447277
noncomputable def c5313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1cf30fcc03c4c0c00c000cc0303cc
noncomputable def c5313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3f8c0333fcff2c0c83f2cfc80fe
noncomputable def c5313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5313tl c5313tr
noncomputable def c5313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5313t⟩
theorem c5313tl_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313tl.values = true := by
  decide +kernel
theorem c5313tr_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313tr.values = true := by
  decide +kernel
theorem c5313t_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5313tl c5313tr (by decide +kernel) c5313tl_closed c5313tr_closed
noncomputable def c5313 : VerifiedNonhalting4 := ⟨c5313M,
  GhostNGram.check_neverHalts c5313M c5313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5313t_closed)⟩
noncomputable def c5314M : Machine 4 := unpackMachine4 21285447277
noncomputable def c5314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0cbfccf0c40f10f333cc00c0c0cf030fcc
noncomputable def c5314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfe30cccff03fb0fecfc8ff2ffc8cfe
noncomputable def c5314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5314tl c5314tr
noncomputable def c5314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5314t⟩
theorem c5314tl_closed : every (GhostNGram.checkLocal c5314M c5314S 1) c5314tl.values = true := by
  decide +kernel
theorem c5314tr_closed : every (GhostNGram.checkLocal c5314M c5314S 1) c5314tr.values = true := by
  decide +kernel
theorem c5314t_closed : every (GhostNGram.checkLocal c5314M c5314S 1) c5314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5314tl c5314tr (by decide +kernel) c5314tl_closed c5314tr_closed
noncomputable def c5314 : VerifiedNonhalting4 := ⟨c5314M,
  GhostNGram.check_neverHalts c5314M c5314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5314t_closed)⟩
noncomputable def c5315M : Machine 4 := unpackMachine4 21349447277
noncomputable def c5315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f1c3c7032cf30fcc00c0c0c0f33fcc
noncomputable def c5315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fc0fecfc8ff2ffcb0fe
noncomputable def c5315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5315tl c5315tr
noncomputable def c5315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5315t⟩
theorem c5315tl_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315tl.values = true := by
  decide +kernel
theorem c5315tr_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315tr.values = true := by
  decide +kernel
theorem c5315t_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5315tl c5315tr (by decide +kernel) c5315tl_closed c5315tr_closed
noncomputable def c5315 : VerifiedNonhalting4 := ⟨c5315M,
  GhostNGram.check_neverHalts c5315M c5315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5315t_closed)⟩
noncomputable def c5316M : Machine 4 := unpackMachine4 21413447277
noncomputable def c5316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c5316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fc0fecfc8ff2ffcb0fe
noncomputable def c5316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5316tl c5316tr
noncomputable def c5316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5316t⟩
theorem c5316tl_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316tl.values = true := by
  decide +kernel
theorem c5316tr_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316tr.values = true := by
  decide +kernel
theorem c5316t_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5316tl c5316tr (by decide +kernel) c5316tl_closed c5316tr_closed
noncomputable def c5316 : VerifiedNonhalting4 := ⟨c5316M,
  GhostNGram.check_neverHalts c5316M c5316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5316t_closed)⟩
noncomputable def c5317M : Machine 4 := unpackMachine4 21669447277
noncomputable def c5317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fc0fecfc8ff2c3fb03203c70f1cf3003030303cc3f303f2
noncomputable def c5317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5317t⟩
theorem c5317t_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317t.values = true := by
  decide +kernel
noncomputable def c5317 : VerifiedNonhalting4 := ⟨c5317M,
  GhostNGram.check_neverHalts c5317M c5317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5317t_closed)⟩
noncomputable def c5318M : Machine 4 := unpackMachine4 20651847277
noncomputable def c5318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3233cb0f1c0c40f130cb3cc3f33ccc00c0ccc0f33fcc
noncomputable def c5318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc3fbc03f0ff03e30f8ff20fcb3f2ffc80fe
noncomputable def c5318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c5318tl c5318tr
noncomputable def c5318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5318t⟩
theorem c5318tl_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tl.values = true := by
  decide +kernel
theorem c5318tr_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318tr.values = true := by
  decide +kernel
theorem c5318t_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c5318tl c5318tr (by decide +kernel) c5318tl_closed c5318tr_closed
noncomputable def c5318 : VerifiedNonhalting4 := ⟨c5318M,
  GhostNGram.check_neverHalts c5318M c5318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5318t_closed)⟩
noncomputable def c5319M : Machine 4 := unpackMachine4 20779847277
noncomputable def c5319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1f0c83f23f33fcc00c03cccf300f1
noncomputable def c5319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc00fc0333ff0feffc8c3e03f8003
noncomputable def c5319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5319tl c5319tr
noncomputable def c5319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5319t⟩
theorem c5319tl_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tl.values = true := by
  decide +kernel
theorem c5319tr_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319tr.values = true := by
  decide +kernel
theorem c5319t_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5319tl c5319tr (by decide +kernel) c5319tl_closed c5319tr_closed
noncomputable def c5319 : VerifiedNonhalting4 := ⟨c5319M,
  GhostNGram.check_neverHalts c5319M c5319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5319t_closed)⟩
noncomputable def c5320M : Machine 4 := unpackMachine4 21099847277
noncomputable def c5320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80f13f33fccc3c7ccc0f330cc00c00cc33333cc
noncomputable def c5320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3fc3fbc03f0ff03e30fbff2cfc8ff200f80fe
noncomputable def c5320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5320tl c5320tr
noncomputable def c5320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5320t⟩
theorem c5320tl_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tl.values = true := by
  decide +kernel
theorem c5320tr_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tr.values = true := by
  decide +kernel
theorem c5320t_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5320tl c5320tr (by decide +kernel) c5320tl_closed c5320tr_closed
noncomputable def c5320 : VerifiedNonhalting4 := ⟨c5320M,
  GhostNGram.check_neverHalts c5320M c5320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5320t_closed)⟩
noncomputable def c5321M : Machine 4 := unpackMachine4 21291847277
noncomputable def c5321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333fccfef0f80fef3fbc320fcbc3100c03cc03c4c3e
noncomputable def c5321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5321t⟩
theorem c5321t_closed : every (GhostNGram.checkLocal c5321M c5321S 1) c5321t.values = true := by
  decide +kernel
noncomputable def c5321 : VerifiedNonhalting4 := ⟨c5321M,
  GhostNGram.check_neverHalts c5321M c5321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5321t_closed)⟩
noncomputable def c5322M : Machine 4 := unpackMachine4 21739847277
noncomputable def c5322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f1f0c8fcc00c03cccf33fcc
noncomputable def c5322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fc0fe3fcbff230fb0fe
noncomputable def c5322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5322tl c5322tr
noncomputable def c5322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5322t⟩
theorem c5322tl_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322tl.values = true := by
  decide +kernel
theorem c5322tr_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322tr.values = true := by
  decide +kernel
theorem c5322t_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5322tl c5322tr (by decide +kernel) c5322tl_closed c5322tr_closed
noncomputable def c5322 : VerifiedNonhalting4 := ⟨c5322M,
  GhostNGram.check_neverHalts c5322M c5322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5322t_closed)⟩
noncomputable def c5323M : Machine 4 := unpackMachine4 20655047277
noncomputable def c5323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c8fccc0c40f133303cc00c00ccc3333cc
noncomputable def c5323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3fc0f80fecfc8ff200fb0fe
noncomputable def c5323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5323tl c5323tr
noncomputable def c5323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5323t⟩
theorem c5323tl_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323tl.values = true := by
  decide +kernel
theorem c5323tr_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323tr.values = true := by
  decide +kernel
theorem c5323t_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5323tl c5323tr (by decide +kernel) c5323tl_closed c5323tr_closed
noncomputable def c5323 : VerifiedNonhalting4 := ⟨c5323M,
  GhostNGram.check_neverHalts c5323M c5323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5323t_closed)⟩
noncomputable def c5324M : Machine 4 := unpackMachine4 20783047277
noncomputable def c5324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f1c3c43f20f333cc00c00ccc330fcc
noncomputable def c5324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300cc3f33fc00300f80fec3fb003
noncomputable def c5324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5324tl c5324tr
noncomputable def c5324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5324t⟩
theorem c5324tl_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324tl.values = true := by
  decide +kernel
theorem c5324tr_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324tr.values = true := by
  decide +kernel
theorem c5324t_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5324tl c5324tr (by decide +kernel) c5324tl_closed c5324tr_closed
noncomputable def c5324 : VerifiedNonhalting4 := ⟨c5324M,
  GhostNGram.check_neverHalts c5324M c5324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5324t_closed)⟩
noncomputable def c5325M : Machine 4 := unpackMachine4 21295047277
noncomputable def c5325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc8fccf0c40f133303cc00c00ccc3333cc
noncomputable def c5325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3330ffc3f03fb0fe3fc803ec0f8cfe
noncomputable def c5325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5325tl c5325tr
noncomputable def c5325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5325t⟩
theorem c5325tl_closed : every (GhostNGram.checkLocal c5325M c5325S 1) c5325tl.values = true := by
  decide +kernel
theorem c5325tr_closed : every (GhostNGram.checkLocal c5325M c5325S 1) c5325tr.values = true := by
  decide +kernel
theorem c5325t_closed : every (GhostNGram.checkLocal c5325M c5325S 1) c5325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5325tl c5325tr (by decide +kernel) c5325tl_closed c5325tr_closed
noncomputable def c5325 : VerifiedNonhalting4 := ⟨c5325M,
  GhostNGram.check_neverHalts c5325M c5325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5325t_closed)⟩
noncomputable def c5326M : Machine 4 := unpackMachine4 20607047277
noncomputable def c5326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f133c40cc00c303000303cc
noncomputable def c5326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fcc0300f80fe0ff80c3
noncomputable def c5326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5326tl c5326tr
noncomputable def c5326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5326t⟩
theorem c5326tl_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326tl.values = true := by
  decide +kernel
theorem c5326tr_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326tr.values = true := by
  decide +kernel
theorem c5326t_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5326tl c5326tr (by decide +kernel) c5326tl_closed c5326tr_closed
noncomputable def c5326 : VerifiedNonhalting4 := ⟨c5326M,
  GhostNGram.check_neverHalts c5326M c5326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5326t_closed)⟩
noncomputable def c5327M : Machine 4 := unpackMachine4 20565447377
noncomputable def c5327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c3000cc030c0cccc30f000c30300cc33f0
noncomputable def c5327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff10f333cc3c33f0cc3300f1
noncomputable def c5327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c5327tll c5327tlr
noncomputable def c5327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce3f3800e303bc0e3ccbf3230cbc320cc83f2
noncomputable def c5327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc3ff0ccfffc0ccc3300fc033c0fcc3
noncomputable def c5327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c5327trl c5327trr
noncomputable def c5327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5327tl c5327tr
noncomputable def c5327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5327t⟩
theorem c5327tll_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tll.values = true := by
  decide +kernel
theorem c5327tlr_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tlr.values = true := by
  decide +kernel
theorem c5327tl_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c5327tll c5327tlr (by decide +kernel) c5327tll_closed c5327tlr_closed
theorem c5327trl_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327trl.values = true := by
  decide +kernel
theorem c5327trr_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327trr.values = true := by
  decide +kernel
theorem c5327tr_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c5327trl c5327trr (by decide +kernel) c5327trl_closed c5327trr_closed
theorem c5327t_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5327tl c5327tr (by decide +kernel) c5327tl_closed c5327tr_closed
noncomputable def c5327 : VerifiedNonhalting4 := ⟨c5327M,
  GhostNGram.check_neverHalts c5327M c5327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5327t_closed)⟩
noncomputable def c5328M : Machine 4 := unpackMachine4 20575047377
noncomputable def c5328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc300f0c3c033000c3030ccc03f0
noncomputable def c5328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83323fc7ff130c8cf1f3c73ccf3303cc03c43f1
noncomputable def c5328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c5328tll c5328tlr
noncomputable def c5328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff03ff38003f00ff0e0f3830efcc83f23c38fce
noncomputable def c5328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33f3cfff3f00fcc3ff30cfc3ff0fc3f
noncomputable def c5328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c5328trl c5328trr
noncomputable def c5328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5328tl c5328tr
noncomputable def c5328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5328t⟩
theorem c5328tll_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328tll.values = true := by
  decide +kernel
theorem c5328tlr_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328tlr.values = true := by
  decide +kernel
theorem c5328tl_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c5328tll c5328tlr (by decide +kernel) c5328tll_closed c5328tlr_closed
theorem c5328trl_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328trl.values = true := by
  decide +kernel
theorem c5328trr_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328trr.values = true := by
  decide +kernel
theorem c5328tr_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c5328trl c5328trr (by decide +kernel) c5328trl_closed c5328trr_closed
theorem c5328t_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5328tl c5328tr (by decide +kernel) c5328tl_closed c5328tr_closed
noncomputable def c5328 : VerifiedNonhalting4 := ⟨c5328M,
  GhostNGram.check_neverHalts c5328M c5328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5328t_closed)⟩
noncomputable def c5329M : Machine 4 := unpackMachine4 20597447377
noncomputable def c5329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c5329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1cf30fcc3333ccc0f33fcc
noncomputable def c5329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c5329tll c5329tlr
noncomputable def c5329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf83f20cf8f3e0cc8f32ffc4c32f0cbf32
noncomputable def c5329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc3ff0ccfffc0ccc33ffbffef00fcc3
noncomputable def c5329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c5329trl c5329trr
noncomputable def c5329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5329tl c5329tr
noncomputable def c5329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5329t⟩
theorem c5329tll_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tll.values = true := by
  decide +kernel
theorem c5329tlr_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tlr.values = true := by
  decide +kernel
theorem c5329tl_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c5329tll c5329tlr (by decide +kernel) c5329tll_closed c5329tlr_closed
theorem c5329trl_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329trl.values = true := by
  decide +kernel
theorem c5329trr_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329trr.values = true := by
  decide +kernel
theorem c5329tr_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c5329trl c5329trr (by decide +kernel) c5329trl_closed c5329trr_closed
theorem c5329t_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5329tl c5329tr (by decide +kernel) c5329tl_closed c5329tr_closed
noncomputable def c5329 : VerifiedNonhalting4 := ⟨c5329M,
  GhostNGram.check_neverHalts c5329M c5329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5329t_closed)⟩
noncomputable def c5330M : Machine 4 := unpackMachine4 20607047377
noncomputable def c5330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330ccc03030ccc303f0cfc333000c3030c3c000c
noncomputable def c5330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323fc7ff100c8cf1f3c7fcccf30fcc03c43f1
noncomputable def c5330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c5330tll c5330tlr
noncomputable def c5330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cf033ffbffe300cf3efcf83f23ccbf320cf83fe
noncomputable def c5330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcfc3ff0fcc3030ccc30f0c0ff
noncomputable def c5330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c5330trl c5330trr
noncomputable def c5330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5330tl c5330tr
noncomputable def c5330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5330t⟩
theorem c5330tll_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tll.values = true := by
  decide +kernel
theorem c5330tlr_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tlr.values = true := by
  decide +kernel
theorem c5330tl_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c5330tll c5330tlr (by decide +kernel) c5330tll_closed c5330tlr_closed
theorem c5330trl_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330trl.values = true := by
  decide +kernel
theorem c5330trr_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330trr.values = true := by
  decide +kernel
theorem c5330tr_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c5330trl c5330trr (by decide +kernel) c5330trl_closed c5330trr_closed
theorem c5330t_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5330tl c5330tr (by decide +kernel) c5330tl_closed c5330tr_closed
noncomputable def c5330 : VerifiedNonhalting4 := ⟨c5330M,
  GhostNGram.check_neverHalts c5330M c5330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5330t_closed)⟩
noncomputable def c5331M : Machine 4 := unpackMachine4 20610263377
noncomputable def c5331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4003130f33c3ccc00c7c0cc00f3300cc000c000cc3033303cc
noncomputable def c5331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33203ccb3332f0cc833323ccc80332c0cc8c0cd30037c00df0334c332
noncomputable def c5331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c5331tll c5331tlr
noncomputable def c5331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbc0f2c03c8c0f200fc8ff32ffcc83f3233ccbcf32cfcc800f2
noncomputable def c5331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30fffcf0c303fcc0fc33c3ccf0cf0c30c30f30c3fc30cf3c3
noncomputable def c5331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c5331trl c5331trr
noncomputable def c5331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c5331tl c5331tr
noncomputable def c5331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5331t⟩
theorem c5331tll_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331tll.values = true := by
  decide +kernel
theorem c5331tlr_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331tlr.values = true := by
  decide +kernel
theorem c5331tl_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c5331tll c5331tlr (by decide +kernel) c5331tll_closed c5331tlr_closed
theorem c5331trl_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331trl.values = true := by
  decide +kernel
theorem c5331trr_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331trr.values = true := by
  decide +kernel
theorem c5331tr_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c5331trl c5331trr (by decide +kernel) c5331trl_closed c5331trr_closed
theorem c5331t_closed : every (GhostNGram.checkLocal c5331M c5331S 2) c5331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c5331tl c5331tr (by decide +kernel) c5331tl_closed c5331tr_closed
noncomputable def c5331 : VerifiedNonhalting4 := ⟨c5331M,
  GhostNGram.check_neverHalts c5331M c5331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5331t_closed)⟩
noncomputable def c5332M : Machine 4 := unpackMachine4 20610295377
noncomputable def c5332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc340f1c034f3000c0c300cc03cc
noncomputable def c5332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3f2c3373cd0cc8cc3
noncomputable def c5332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c5332tl c5332tr
noncomputable def c5332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5332t⟩
theorem c5332tl_closed : every (GhostNGram.checkLocal c5332M c5332S 1) c5332tl.values = true := by
  decide +kernel
theorem c5332tr_closed : every (GhostNGram.checkLocal c5332M c5332S 1) c5332tr.values = true := by
  decide +kernel
theorem c5332t_closed : every (GhostNGram.checkLocal c5332M c5332S 1) c5332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c5332tl c5332tr (by decide +kernel) c5332tl_closed c5332tr_closed
noncomputable def c5332 : VerifiedNonhalting4 := ⟨c5332M,
  GhostNGram.check_neverHalts c5332M c5332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5332t_closed)⟩
noncomputable def c5333M : Machine 4 := unpackMachine4 20610375377
noncomputable def c5333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03cc
noncomputable def c5333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3f20ff73fd0cc8cc3
noncomputable def c5333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c5333tl c5333tr
noncomputable def c5333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5333t⟩
theorem c5333tl_closed : every (GhostNGram.checkLocal c5333M c5333S 1) c5333tl.values = true := by
  decide +kernel
theorem c5333tr_closed : every (GhostNGram.checkLocal c5333M c5333S 1) c5333tr.values = true := by
  decide +kernel
theorem c5333t_closed : every (GhostNGram.checkLocal c5333M c5333S 1) c5333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c5333tl c5333tr (by decide +kernel) c5333tl_closed c5333tr_closed
noncomputable def c5333 : VerifiedNonhalting4 := ⟨c5333M,
  GhostNGram.check_neverHalts c5333M c5333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5333t_closed)⟩
noncomputable def c5334M : Machine 4 := unpackMachine4 20610399377
noncomputable def c5334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cc33f0f0fdcff40f100c03ccc0f4332
noncomputable def c5334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5334t⟩
theorem c5334t_closed : every (GhostNGram.checkLocal c5334M c5334S 1) c5334t.values = true := by
  decide +kernel
noncomputable def c5334 : VerifiedNonhalting4 := ⟨c5334M,
  GhostNGram.check_neverHalts c5334M c5334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5334t_closed)⟩
noncomputable def c5335M : Machine 4 := unpackMachine4 20687047377
noncomputable def c5335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff20ffc433f103fc40f3203f30cff000f30c3f0000c0c0f003fc000f1
noncomputable def c5335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ffc3fff0cffc03ffc0ffc0fffc03fc3fc3c00fccfce30f380fce0cf0c30ff
noncomputable def c5335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c5335tl c5335tr
noncomputable def c5335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c5335t⟩
theorem c5335tl_closed : every (GhostNGram.checkLocal c5335M c5335S 2) c5335tl.values = true := by
  decide +kernel
theorem c5335tr_closed : every (GhostNGram.checkLocal c5335M c5335S 2) c5335tr.values = true := by
  decide +kernel
theorem c5335t_closed : every (GhostNGram.checkLocal c5335M c5335S 2) c5335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c5335tl c5335tr (by decide +kernel) c5335tl_closed c5335tr_closed
noncomputable def c5335 : VerifiedNonhalting4 := ⟨c5335M,
  GhostNGram.check_neverHalts c5335M c5335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5335t_closed)⟩
noncomputable def c5336M : Machine 4 := unpackMachine4 20696647377
noncomputable def c5336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10cc80f230c433100c00cc0f30f31
noncomputable def c5336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccffcf38cc3cc380cec338fc3
noncomputable def c5336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5336tl c5336tr
noncomputable def c5336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5336t⟩
theorem c5336tl_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tl.values = true := by
  decide +kernel
theorem c5336tr_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tr.values = true := by
  decide +kernel
theorem c5336t_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5336tl c5336tr (by decide +kernel) c5336tl_closed c5336tr_closed
noncomputable def c5336 : VerifiedNonhalting4 := ⟨c5336M,
  GhostNGram.check_neverHalts c5336M c5336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5336t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
