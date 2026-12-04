import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c134M : Machine 4 := unpackMachine4 867908857
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccc0c7ff0f033ccc33c3cf000c0c30f0c0ff0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccdc034c0df0c40f1c3c40cd
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8f02fc0803ef0083023f37fcd300b302
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f333f8ffeccf8f3efcfb033
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 867908877
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cd30340cdff300f1c3c70cd
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccf803ec0f8c3ecc08f02c008c020c0bf02
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3cff8ffefcfb0fe33f8033
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 867908897
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0bc3cdcc00803cd0c33730cd30f34300d3c03000f10c3c000300c0c0f030cc3c000cd
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcc03f330fcfc033cc3f8c033003cfc33e00cf8c33e000f83f02cfc08ff020c0f830fe
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 867908937
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33f0cf333c0c0030c0c3c30ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f33cf8c3e0cf8cfe0c083cd3f340cd3034f0d333403e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 867908957
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f8fcd0c08ccd3c340cd0f34c3e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 867908977
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c0df033cccff33cf03fc3c3000c0c3033c3ff0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff803e30f8fcd33343cd0c0833e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 867909037
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff803e30fbfcd0f34fcd0c0833e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 867909057
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3037c0df0c7cfcfff00f1ffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f3fcf833e3cf8cfe30f830200f8fcdf3343cdff37c3e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 867909077
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7ff0f0f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8c3ef0f833efc0803e0c0b3023c0b03e
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffefcf8cfef3fb033
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 867909097
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3c0f000f10c03430f0000c030303c0c330f0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0bf00200c0bc3cdcc33403cd30f373002
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf8033e30cf8003ecfc08ff02ffc08303e
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcc03f330fcff033cc3f8c033f00cc00f3
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 867909137
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff03f03fc3c3000c0c3033c3c3c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe30f833e3ff8fcd0c08ccd30340cd0f3403e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 867909157
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0337cfcfff00f133c0ff000c0c30f0c3c3c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f300f8c3e0f34fcd0c0833e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 867909177
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cfcfff00f133c0ff000c0c30f0c3c3c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f300f8c3e33343cd0c0833e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 4771908817
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdc008302c3c4c0d00c0c3003c40cd
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033fc0803ec0f8c33
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 17571908817
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdf008302c3c4c0d00c0c3003c40cd
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033fc0803ec0f8c33
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 5027908817
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f80f330340cd00c0c3003c4302
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 164708817
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f3130c7c310cc7f31
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3e0c0803e30f833e
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1572708817
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30003c003e0300c03030c03400cd000c03030003c40302
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4132708817
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c003030803e0c0c0023c340cd03c403030c0f303034302
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 14372708817
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc003e0300c03030c03400cd000c03030003c40302
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 16932708817
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008f0d03340f100c0c303cc0c0d
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0033c08cc200f8303
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 484708817
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c4f3100c4c31f0c7f31
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340cdf034f0dfc34ccd
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3e0c0803e30f833e
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 804708817
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f3130c7c313cc40f1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c156tll c156tlr
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf3efcfbc3e00f8c3e0cfbfcd0f34fcd3334f0dfc340cdf334302
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 25188708817
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d03340f13fc3ff03037f3033c3c3000c0c303cc3cf0
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cf8f3e00ccf0200f8c020f34fcd0c08c3e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 4772708817
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc00830203c4c0d00c0c303cc0f0d
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc3300f803330ccf33
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 17572708817
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f3080cdf00830203c4c0d00c0c303cc0f0d
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3ccff3300ccc33f0cfcf3
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2597348897
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a870000281714a0000a050e280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d130a528000281
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1c7ab6ad40007438ae294a528000), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 3877348897
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d1300000003281
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382438e0000e09a870000382000139e0e0807a80006ce
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1955149644674) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1c7ab6ad421c771ce739c0038000), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1955149644674) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 7717348897
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f2000eba0f7680034543dda0745150f76b9d14543dda073a280f76b9ce8a000000000600f7680001803dda003a2800098000aa8
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d4d01ee000f4d407b81d1d3501eee7474d4000000328101f2e746ba000c8075ae80032e8d6ba0002800050d
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33422121704) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee01d5b580000ebac9e00011aeb27807b80006d600000ae8e0800056ba382000ee8d75940000eb5d6500011ad7594000000a996
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed439ce747bb500001c3eed4000e747bb500739d1c0038eb5bea000e01eb378003ba3acde000e0056fa8003c6b5bea
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33212815062) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940006757) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d6a3ad5d1a8075002ae7440e8b9ce039c00380018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33422121704) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33212815062) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940006757) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 8997348897
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3dda003a28407b8003d350000000ca063d280002816c7a0000a04002800050d294a0000a0407c8003ae8003201d6ba00098000aa800000000600f7680001803dda000d153a528000281
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb5beabb500001c3c003807acde01ee0001b5807b80756d6000e0056fa800056ba3820000002a6580000eb5d65000000575340038075d6500000ae8e080000ebac9e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219212209849) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 9 3 5 0x363d01ef76c4f7680078f4bd294a528000), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219212209849) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 10277348897
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39ce0000e0ba738000382000e01d759407b8003d35000000575340000eb5d650000000ca0407c8003ae8003201d6ba00098000aa800000000600f7680001803dda000d150002800050d
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb5beabb500001c3c003807acde01ee0001b5807b80756d6000e0056fa80000ebac9e3dda003a28800056ba3826c7a0000e0800002ba3820000002a65aed88000eba
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2461955785602) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 9 3 5 0x363d01ef76c4f76c7a7e9ce739c0038000), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2461955785602) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15397348897
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a878000281794a0000a050f280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d130a528000281
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1e7ab6ad4000743caf294a528000), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 16677348897
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d1300000003281
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e78000027838243ce0000e09a878000382000139e0e0807a80006ce
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2092588598146) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1e7ab6ad421e779ce739c0038000), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2092588598146) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 20517348897
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f2000eba0f7680034543dda07c5150f76bdf14543dda07be280f76bdef8a000000000600f7680001803dda003e2800098000aa8
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d4d01ee000f4d407b81f1d3501eef7c74d4000000328101f2f7c6ba000c8075ae80032f8d6ba0002800050d
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33422252776) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee01d5b580000ebac9e00011aeb27807b80006d600000ae8e0800056ba382000ef8d75940000eb5d6500011ad7594000000a996
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed43def7c7bb500001e3eed4000f7c7bb5007bdf1c0038eb5bea000e01eb378003be3acde000e0056fa8003c6b5bea
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33217009366) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940006757) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d6a3ad5f1a8075002af7c40f8bdef03de003c0018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33422252776) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33217009366) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940006757) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 21797348897
noncomputable def c168tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1efd00015ae801eed056b545401eedad6b5454000f900003ae801eed0000345401eed00015454000000000018001eed000001800001300000aa801eed002b5454
noncomputable def c168tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ddb300000af800019ad6b5ae8000f9ad6b5ae801efdad6b5ae8000f9056b5ae8000f9002b5ae801efd002b5ae800019056b5ae801efd056b5ae8
noncomputable def c168tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 107374664424) c168tlll c168tllr
noncomputable def c168tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eedad6af8a101eed0000f8a101eed002af8a101eed056af8a100000000032813ddb3002b5af83ddb3056b5af83ddb3ad6b5af8000050000050d
noncomputable def c168tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eed056b5d4d0000000015d4d01eed00015d4d01eed002b5d4d3ddb1056b5f3d3ddb100000f3d3ddb100015f3d3ddb1002b5f3d3ddb1ad6b5f3d
noncomputable def c168tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060856937781) c168tlrl c168tlrr
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088185799105272) c168tll c168tlr
noncomputable def c168trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ba382000f7002b5d75000f7056b5d75000f7ad6b5d7500000ad6b5d650000700075d650000000eb5d6500007056b5d6500007ad6b5d65
noncomputable def c168trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eed002be9c6000f7056baeb6000f7ad6baeb601eed0001e9c600000ad6bac9e00000ad6ba382000000000a9960000000ebac9e000f7002baeb6
noncomputable def c168trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 493593474) c168trll c168trlr
noncomputable def c168trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7ad6bacde000f7ad6b56d6000070007acde00007056bacde000f7002b56d601eedad6be9c6000f7000006d6000f7000756d6000f7056b56d6
noncomputable def c168trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3dda8ad6b57d73dda8000157d73dda8002b57d73dda8056b57d73dda80000078f0000700eb5bea00007056b5bea00007ad6b5bea3dda8000007d7
noncomputable def c168trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064860138) c168trrl c168trrr
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34003347040710) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34006165577037) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xad6b5056b500eb5002b500075000150000300000), (unpackWindows 4 4 5 0xf701eed0000700000), c168t⟩
theorem c168tlll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlll.values = true := by
  decide +kernel
theorem c168tllr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tllr.values = true := by
  decide +kernel
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 107374664424) c168tlll c168tllr (by decide +kernel) c168tlll_closed c168tllr_closed
theorem c168tlrl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlrl.values = true := by
  decide +kernel
theorem c168tlrr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlrr.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060856937781) c168tlrl c168tlrr (by decide +kernel) c168tlrl_closed c168tlrr_closed
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088185799105272) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trll.values = true := by
  decide +kernel
theorem c168trlr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trlr.values = true := by
  decide +kernel
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 493593474) c168trll c168trlr (by decide +kernel) c168trll_closed c168trlr_closed
theorem c168trrl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trrl.values = true := by
  decide +kernel
theorem c168trrr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trrr.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064860138) c168trrl c168trrr (by decide +kernel) c168trrl_closed c168trrr_closed
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34003347040710) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 3) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34006165577037) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 23077348897
noncomputable def c169tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x72640038280528d9bf66900ef5fb37e780ef60b37e785e64003828052bc0036c746ae40036c744e6c000060000000000600524c0000600003400022200ef4eb37e78
noncomputable def c169tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x6ae60b36cfc52bc0036d0452bdfb36cfc6ae5fb36cfc52be0b36cfc003d9bf66c052bceb36cfc0ef40033aa8528c1c166906ab41c16690003c19d66c06ae4eb36cfc
noncomputable def c169tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7333014890128) c169tlll c169tllr
noncomputable def c169tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1fb32c3d5ea4003404d0014000100d000001128350000eb32c3d5e660b37f0872660b37f085e65fb37f085e64eb37f087264eb37f087265fb37f0800000030a01
noncomputable def c169tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xed5fb33cb50ed60b33cb572a5fb3848d5ea60b3848d72a60b3848d6ae41c148650e9c003546d52bd9bf48656ae59bf486552bc1c148655ea5fb3848d
noncomputable def c169tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7878043975757) c169tlrl c169tlrr
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7345468042500) c169tll c169tlr
noncomputable def c169trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1ceb36a5a001dfb36a5a72a4000262e0e9c0003646001c0114e520000eb01e1e0001fb01e1e00019960e02001d9bf60f500008940e0200000081a165ea4000262e
noncomputable def c169trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xed59bf72ce0ed41c172ce5ea60a446be72a60a446be0ed419d72ce6ae59c232a65ea5fa446be6ae41a032a6001c1aa7a9e52bc1a032a652bd9c232a672a5fa446be
noncomputable def c169trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8064821850) c169trll c169trlr
noncomputable def c169trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5ea419d5eee72a419d5eee6ae60bb52da0ed5fa45ae60ed60a45ae652bdfbb52da6ae5fbb52da52bcebb52da52bc00b52da6ae400b52da6ae4ebb52da52be0bb52da
noncomputable def c169trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x5ed81c176cf72d81c176cf72d819d76cf5ed99bf76cf72d99bf76cf5ed8000160f72d8000160f72a59bf5eee5ea41c15eee72a41c15eee5ed819d76cf
noncomputable def c169trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6504086200046) c169trrl c169trrr
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7946009302) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7543283957) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 7 0x1c166fe0b37ecceb30674011000c000), (unpackWindows 8 2 7 0x6ae43b552bdca95ea43a7001c000), c169t⟩
theorem c169tlll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlll.values = true := by
  decide +kernel
theorem c169tllr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tllr.values = true := by
  decide +kernel
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7333014890128) c169tlll c169tllr (by decide +kernel) c169tlll_closed c169tllr_closed
theorem c169tlrl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlrl.values = true := by
  decide +kernel
theorem c169tlrr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlrr.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7878043975757) c169tlrl c169tlrr (by decide +kernel) c169tlrl_closed c169tlrr_closed
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7345468042500) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trll.values = true := by
  decide +kernel
theorem c169trlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trlr.values = true := by
  decide +kernel
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8064821850) c169trll c169trlr (by decide +kernel) c169trll_closed c169trlr_closed
theorem c169trrl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trrl.values = true := by
  decide +kernel
theorem c169trrr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trrr.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6504086200046) c169trrl c169trrr (by decide +kernel) c169trrl_closed c169trrr_closed
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7946009302) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7543283957) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 7717348997
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03cfc3f3f0ff3c3f0f03f3c033f0ffcc3fc30fccc3f030000c030300f0c0f0f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0343c0dfff33fcccfcf3000f1ffc33fc0cfcc33f00cfffc0300c0f033f0cc
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0ffc8003e0f3c80f320c3c833f23ff340fcd0ff3433cd3c334fccd3cf340332
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03cfffe0003cfc0f3f3f8ff3e3c3f80f3e0ccf8f33e0fcf8f3fe
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 20517348997
noncomputable def c171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc0fcf0fc3c00cf00f3c3fcf0
noncomputable def c171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c171tlll c171tllr
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03403f10c037ffccff333f3cc003c7f0ccffc3030ccff030fff0fffc3f00cfcc303ccc
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c171tll c171tlr
noncomputable def c171trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3433cd3cf34fccd0c334f0cd0f33403cd
noncomputable def c171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf833f20ffc830f23ff34033203cc83cf2
noncomputable def c171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c171trll c171trlr
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc033f3ccfcf03f3cff8fffe3f0fcf0fe0fcf8ff3e3ccf8fc3e00cf8333e03cf8fcfe
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c171t⟩
theorem c171tlll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlll.values = true := by
  decide +kernel
theorem c171tllr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tllr.values = true := by
  decide +kernel
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c171tlll c171tllr (by decide +kernel) c171tlll_closed c171tllr_closed
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trll.values = true := by
  decide +kernel
theorem c171trlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trlr.values = true := by
  decide +kernel
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c171trll c171trlr (by decide +kernel) c171trll_closed c171trlr_closed
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 2597349097
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a970000281714a0000a052e280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d330a528000281
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5c7ab6ad480074b8ae294a528000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 3877349097
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d3300000003281
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e7800002783824b8e0000e09a970000382000139e0e0807a80006ce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1955149644674) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5c7ab6ad4a5c771ce739c0038000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1955149644674) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 8997349097
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1900075ae8000f9001d5ae801eed739d54d401eed001d54d401eed039d54d4000f900003ae801efd739ceac001efd001ceac001efd039ceac00001300000aa8000000000018001eed0000018001efd0000eac001eed000034d4
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xeb5d650000703ab5d650000000015d4d01eed739ce825000f700003d350000700075d6501eed001ce825000050000050d01eed0000e8250001973ab5ae8000f9739d5ae80001903ab5ae8000000000328101eed039ce825
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1069507500776) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xf7739d0eb6000f7000006d6000f7001d0eb60000000ebac9e00000756bac9e000f7039d0eb600000ad6ba38200000002ba382000001d6ba382000f7039d5d7500000756b5d65000f7001d5d75000f7739d5d75000000000a996
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3dda9039ce7573dda9739ce7573dda90000e75700007756b5bea3dda90000070f3dda9001ce7570000773abacde0000700015bea000070007acde000f703ab56d6000f773ab56d60000703abacde0000700eb5bea
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060857403094) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32005381477) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x756b573ab503ab500eb5739d5039d5001d50007500015739ce039ce001ce0000e0000300000), (unpackWindows 4 4 5 0xf701eed0000700000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1069507500776) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 3) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060857403094) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 3) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32005381477) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 10277349097
noncomputable def c175tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed8feb5fb8bb6201d7ee2ed88eb5fb8bb635ad7ee2ed88000fb800000000600f76800018000260002aa2ed88003fb8
noncomputable def c175tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb63faffee2ed88ebffb8bb635affee2ed8801ffb8bb623fd7ee2ed8d7f5fb8bb63ffd7ee2ed8807ffb8
noncomputable def c175tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219216359352) c175tllll c175tlllr
noncomputable def c175tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7683f54d43dda3ad5350f76d6b54d43ddbfad5350f7680034d4bb623fffee2ed8d7fffb8bb63ffffee0f7680754d4
noncomputable def c175tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dda0ffd350f76d6bf4d43ddbfafd350f76807f4d43ddb5fd5350f76fff54d43dda007d350f768ebf4d4
noncomputable def c175tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062618485972) c175tllrl c175tllrr
noncomputable def c175tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219216400312) c175tlll c175tllr
noncomputable def c175tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8ff5ae800335ad6ba000cfeb5ae801f20fd6ba000c8075ae83ddb5ffd350f76ffff4d401f2000eba000c8eb5ae8
noncomputable def c175tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dfa3ffeba0f7efebfae83dfa0ffeba0f7e8ebfae801f3ffd6ba0f7e801fae83dfa01feba0f7ed6bfae8
noncomputable def c175tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33512446696) c175tlrll c175tlrlr
noncomputable def c175tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf76febfd453dda01ff514f768ebfd453ddb5aff51407b8003d353dfbfffeba00000003281000a0001434f76801fd45
noncomputable def c175tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xffad75940000eb5d6500015ad75940000015d4d3dda3fff514f76d7ffd453ddbffff5140038075d65
noncomputable def c175tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062605946181) c175tlrrl c175tlrrr
noncomputable def c175tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064841509608) c175tlrl c175tlrr
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062618526932) c175tll c175tlr
noncomputable def c175trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf76800e8a60000002a6580000ebac9e00015aeb27800002ba38201ee3fd75d407bd7f5d7501efffd75d400056ba382
noncomputable def c175trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ee0febad8f76d7ee8a63ddbffba298f7683ee8a63dda3aba298f76d6ae8a63ddbfaba298f768fee8a6
noncomputable def c175trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062602205350) c175trlll c175trllr
noncomputable def c175trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8ff56d601ef5ad5b5807bfeb56d601ee0fd5b5807b80756d601ef5febad807bfffaeb601ee0001b5807b8eb56d6
noncomputable def c175trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb520001c3c003d6b5bea000ffad6fa80038015bea01efffd5b58003807acde000ffaeb3780038eb5bea
noncomputable def c175trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33244010198) c175trlrl c175trlrr
noncomputable def c175trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33168535222) c175trll c175trlr
noncomputable def c175trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed4801f757bb523fd5d5eed4d7f5757bb53ffd5d5eed4feb5757bb5201d5d5eed48eb5757bb535ad5d5eed483f5757
noncomputable def c175trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb520001dfeed4d7ff757bb53fffdd5eed483ff757bb523afdd5eed4d6bf757bb53fafdd5eed48fff757
noncomputable def c175trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138986327) c175trrll c175trrlr
noncomputable def c175trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb53ffd5dfeed48ff577fbb535fd5dfeed4feb577fbb5201d5dfeed48eb577fbb535ad5dfeed483f577f
noncomputable def c175trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb53fffddfeed48fff77fbb535ffddfeed4febf77fbb5201fddfeed48ebf77fbb535afddfeed483ff77f
noncomputable def c175trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138593151) c175trrrl c175trrrr
noncomputable def c175trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138478463) c175trrl c175trrr
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138478423) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33155931509) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xffff5ffc7ff83fffd7f5afc75f807f003fffd6bfa8ff507ebfad6b5a8eb500ea00540018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c175t⟩
theorem c175tllll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllll.values = true := by
  decide +kernel
theorem c175tlllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlllr.values = true := by
  decide +kernel
theorem c175tlll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219216359352) c175tllll c175tlllr (by decide +kernel) c175tllll_closed c175tlllr_closed
theorem c175tllrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllrl.values = true := by
  decide +kernel
theorem c175tllrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllrr.values = true := by
  decide +kernel
theorem c175tllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062618485972) c175tllrl c175tllrr (by decide +kernel) c175tllrl_closed c175tllrr_closed
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219216400312) c175tlll c175tllr (by decide +kernel) c175tlll_closed c175tllr_closed
theorem c175tlrll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrll.values = true := by
  decide +kernel
theorem c175tlrlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrlr.values = true := by
  decide +kernel
theorem c175tlrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33512446696) c175tlrll c175tlrlr (by decide +kernel) c175tlrll_closed c175tlrlr_closed
theorem c175tlrrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrrl.values = true := by
  decide +kernel
theorem c175tlrrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrrr.values = true := by
  decide +kernel
theorem c175tlrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062605946181) c175tlrrl c175tlrrr (by decide +kernel) c175tlrrl_closed c175tlrrr_closed
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064841509608) c175tlrl c175tlrr (by decide +kernel) c175tlrl_closed c175tlrr_closed
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062618526932) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trlll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlll.values = true := by
  decide +kernel
theorem c175trllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trllr.values = true := by
  decide +kernel
theorem c175trll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062602205350) c175trlll c175trllr (by decide +kernel) c175trlll_closed c175trllr_closed
theorem c175trlrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlrl.values = true := by
  decide +kernel
theorem c175trlrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlrr.values = true := by
  decide +kernel
theorem c175trlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33244010198) c175trlrl c175trlrr (by decide +kernel) c175trlrl_closed c175trlrr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33168535222) c175trll c175trlr (by decide +kernel) c175trll_closed c175trlr_closed
theorem c175trrll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrll.values = true := by
  decide +kernel
theorem c175trrlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrlr.values = true := by
  decide +kernel
theorem c175trrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138986327) c175trrll c175trrlr (by decide +kernel) c175trrll_closed c175trrlr_closed
theorem c175trrrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrrl.values = true := by
  decide +kernel
theorem c175trrrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrrr.values = true := by
  decide +kernel
theorem c175trrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138593151) c175trrrl c175trrrr (by decide +kernel) c175trrrl_closed c175trrrr_closed
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138478463) c175trrl c175trrr (by decide +kernel) c175trrl_closed c175trrr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138478423) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33155931509) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160
