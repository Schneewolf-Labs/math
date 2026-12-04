import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c220M : Machine 4 := unpackMachine4 1031104677
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c1cff3001c3070fc00f00fccfc003033c03f03fc03fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3c0cccce3f380f33c08302cc0b3cdc3343cd3008c0e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1034304677
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff000f00fc33c03f000c00f0c3c33f0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x23f043cdcf343c1cff00c1c3073c1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e0338f023008302cc0800e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc0330f3b3ce3f3b033
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1047104677
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc00ff00c3c0ffc0003c003f03cf00cfc030f0000c000f0033c00ff0
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0080c0200f340fcd000080c0d00c340fc10030403c1000340f0d
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3800330c3383cce0cf383c0e0cc383f020cc080f020c0383f0e
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3333cc03f330fcc0f3333ccc0333030cccc3330cccc0f3
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1050304677
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc00ff00c3c0ffc0003c003f03cf00cfc030f0000c000f0033c00ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c083f02030083c020cc080fcd000080fc10030403c100f343002
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3800330c3383cce0cf38330e03c383c0e0c0380c0e00c383f0e
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3333cc03f330fcc0f3333ccc0333030cccc3330cccc0f3
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1059904677
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff0ffc3cf000c3c3033c03f0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343c13337ffc03f3cfc0ff00c1
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbc023f37fcd3008302
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303ccffefcf8cfef3fbffe
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1063104677
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c03f0ff0ffc003cf3c03f000c303033c33f0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c10ff33fcf004cc1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0230f8302cc08f023f37fcdf3343cdcf34c02
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3fcf8cfe0cfb33e3cf8ffe
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1075904677
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043fc030403c00c0cf00fc00fc
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303cccfe300830230f8ffe
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1079104677
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0ff00c10f0403c00c0cf00fc00fc
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303cccfe300830230f8ffe
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1027912677
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x804de0b400000032010001098c8048bc01375d422fc04deb030ff0137ac0c3f004dd7508bc5e1b7ac5b3a0026e630b60000ea40009784d63000000001800001784c600002000058c01160026e630fc5e1b7ac
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f85a6f0db300009bc264d785a6f0db322cc000120d787a6f0f6e7e1e9bc3db99d300004835e1600259796ce800030201169bc3d39f87a6f5c7901169bd71e5787a6f5c7901160000c09f85800965e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3347391412341) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x137bc269bc00048000), (unpackWindows 11 3 5 0xb6770fc11787e1ebc3f0b63f0b5e16022c0020000), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3347391412341) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1031112677
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccf00f3c33cf0cc3c00cf0000c300300c3c30cf0
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1333f0c001003040cfc003f300fc303f30cfc
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300200f3703cd30f3433c100f0703c130f0733c1
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3ccccf330fcccc033cc0383f0ecfc380f33
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1037512677
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003043ff0000c030f0033c0003c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcc0f3330fcc3f0e03f3430020c038c033
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1043912677
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0400fc033f000c10ffc0003c000c030f0033c00c3c
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3300cc0f3330fcc300e03f3430020fc083f0e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1047112677
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x340c0d0030400fc033f003c1000f03cf00ffc030f0000c000f0033c00c3c
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff303cccc033330cccf330fc38300e0f0383c0203f3430020fc080033
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1050312677
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x200f340fcd0030400fc033f003c1000f03cf00ffc030f0000c000f0033c00c3c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff333cccc3f3330ccc033030cc0f330fc380c0e0f038000e0f0083f020c0380033
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1063112677
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fc000f3c03c003f330f0000c3c0300c3c00cf0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c304f00100304fcfcf33f03cfccf3f3fcfc
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f83002cc00803cd00f04f3c1fcf07c3cd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccc0f333fccfff3e0fcfb3f3e3fcf8c033
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1075912677
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc0f330c0f803cd0c0083f3e0030400fc033f00cf0000c030f0000f003c1
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1079112677
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd033f000c100f04003c000c030f0033c000fc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccc03300ccc333e00f3430020c0f83f3e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1027928677
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f0cfcf3f3cf000c303033c003c
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff4c02f03b3fd3307cc10ff4ffd
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1031128677
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc02f038ffd0ff73fdfff40c1f3f300100f003033c3cf033f30c1
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1034328677
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f07cfcc3f0cfc0307cf000f30f000c00f033c00fc
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0333008c0ef038ffdfff43fd3f07fc1cff7002
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1037528677
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfffd0ff4ffd3008cfcf3f3cf000c0cf000f00c1
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1043928677
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc02f03bffd0ff4ffd300bcfcf0f0cfc00f003033c3cf030f00c1
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1047128677
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4cfcf3f00c1f3c003c00c3c3033c3c3c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc02f038ffd33f7cfd0ff7ffd
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1050328677
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cc00e0008c0230383c133f00c100f003003c0cf003f03fd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1059928677
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0f0cfcf3f3cf000c3c3033c003c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbffdf3f43fd3ff4c02
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1063128677
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c003c00c303033c303c
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff4c02f0fb3fd3307cc10ff4ffd
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1066328677
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb0333008ffdfff7c020304cfcf3f3cf000c0cf000f03fd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1069528677
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc333008ffdfff7c3e0304cfcf3f3cf000c0cf000f03fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1075928677
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c02f0f8cfc00c0cf000f00c1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1079128677
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f003c00c0cf0f3c3c3c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0fbffdf3f43fd3ff4c02
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1024736677
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1f3c003c00c303033c303c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ff7ffd30083fdf0f4cfdf3f73fd
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1027944677
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fdcff4c02c0f00c100c0cf000f30c1
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1031144677
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fdcff4c0203070c100c0cf000f303d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1034344677
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070fc03070c133c003c00c00f0c3c00fc
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0e3338033c008c020ff73fd000b00e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1050344677
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f03ff0000f00c3c033c03cf0000c000f00c3c033f0
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x383c020cc083f0200008300200f0403fd03ff40c02
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce000cc30ce0f33833ce0cc380f0e030383c0e00c383f0e
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc0f3333ccc3f330ccc0f33030cccc3300ccccf33
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1059944677
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f00bffd3008cfe0ff7c3c0307cf000c0cf000f0ffd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1063144677
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f00bffd3008cfe0ff40c1f0f7cf000c0cf000f0ffd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1066344677
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f0f8c02f008cfe3ff40c10ff7cf000c0cf000f3ffd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1075944677
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233f83fc00c0cf000f00c1
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1079144677
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0233f80c100c0cf000f03fd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 2304752677
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033333c3fdcff4c02c0f00c100c0cf000f30c1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 8704752677
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccfc0ccc02330b00f03f433c0304cf000c0c3000f03fd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 15104752677
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00bffd300b0330ff7c3c0307cf000c0cf000f0ffd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22784752677
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc02c0cc0c100c0cf000f03fd
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1027968677
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc0f00fcc3f33f03fc0cf000c30300fc003c
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3b0333008c0e3338fc10ff43c1c304cc1cf073fd
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1031168677
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3f03fccff0ff000f03f000c0cf0cfc00fc
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3b0333008c0e333b0fd0ff4fc10f073c1c0f73fd
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1034368677
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f073fcc3f03fc030403ccfc0ff033c003003c30f00fc00fc
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfce00cc3cec338ccecf38c0e003b00ec0083fdcff400230080ce
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1047168677
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f00ff00ffc0003c033c03cf0000c000f00c3c033f0
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4003d030f4033d0030403c1033f003fc03ff00fc1
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3383c0e0cc383f0e0cc083f0203ff430020f008300e
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc0f3333ccc3f3330ccc3330cf383fce300cccf33
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1050368677
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cfc0ffc0003c030f03cf00cfc030f0000c000f0033c00ff0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c020cc0800020c0080c0203f0403fd03ff000c100f040ffd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf383fce0fc3830ce0f338030e0cc380c0e00038300e0f0380f0e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcccf33303ccccf300cccc333300cc0c33330cc0f33
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1059968677
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffcf0f03f000f0cf000c3c30f3c00fc
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfef0f8cfe3ff8c02f008ffdf3f43fdfff4c3e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1063168677
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0ff0ffc003cf3c03f000c303033c33f0
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffcf0043fcc3f0cfcf3f33fc
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff7c3df3f43fdcf04fc13307cc10f07fc1
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff4c0230f8cfe
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1066368677
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc0fc003c00c0cf0f3c00fc
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cccfef3f8ffef008c3e3ff7ffd300bc3e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1075968677
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffb03330f83fd3008cfe03040fc0ff03f000c0cf000f03c1
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1079168677
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333f8ffe30080fd0ff4c3e03040fc0ff03f000c0cf000f03c1
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1027976677
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc0ff33fc00f303c00c303033c00fc
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0e3338fce0ff73fd0f073c13f04c02
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1031176677
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cff300103040fcc3f003c00c0cf0c0f03fc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcec0ccc023038ccec3f43fdcf04fc1c0f73fd
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1034376677
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033cf38cce0f38fce033b00e3038c02000b002003b0ce
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1050376677
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f003fc000f00c3c003f03cf00cfc030f0000c000f0033c03ff0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33020fc083002030083c0200ff40ffd0030403c103f040002
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0ff383f0e0c3383cce00c38330e0c0380c0e0f0380f0e
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcccf33303ccccf300cccc333300cc0c33330cc0f33
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1059976677
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c133f7ffcf3f03fc030403cf0f0cf000c3c30f3c00fc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbc0230fbffd0ff4ffd300bc3e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1063176677
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1c304cc1f0043fccff00c103f003cc0f0cf000c3030f3c30fc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333f8ffe3008ffdfff4c3e0ff4cfdf3f7fc1cf04fc1f0f73fd
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1066376677
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c10f043fd00f00fc00c0cf0f3c03fc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3e300bc0230f8cfe
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1075976677
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffec0ccc3e0ff4c0233f83fc030403c00c0cf003f03c1
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1079176677
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffb03330f83fd3008cfe0f043fc030403c00c0cf003f00fd
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3584784677
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f08c02030b03303f40c100f403c00c0cf000043fd
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 8704784677
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c080fd0cf00c10ff4cf03fc033000c0c303cc003c
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f0f3cfcf0330f08fc2cccf00f
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 24064784677
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c2c0cc0ff03043fd00c0cf000f0c02
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1027992677
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c10ff00fcc3f33fc00f33f03fc0cf000c30300fc303c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf0333338fce0fcf3fd3008fc10f073c10ff4c0e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1031192677
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3043c1c0043fccff00c103f0ff000f03f000c0cf0cfc30fc
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333ccfcec0cc3f3303b3fd300b0fd3f0703d0ff4cce
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1034392677
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff73c13f070c10ff33fc03043c1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc338c0e033800e000b002300b00e
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc0330f3b3ce3f3b033
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1047192677
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf40ffc003040fc103fc0003c000c030f000fc003fc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30ff38c033033cc3cce00ff430020c33833ce
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1050392677
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cfc0ffc0003c030f03cf00cfc030f0000c000f0033c00ff0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc083f020c0080c020f00803fd03ff403c103ff000c103f040002
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3800330c3383cce0cf38330e03c383c0e0c0380c0e00c383f0e
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff333fccc0f3333ccc3f330ccc0f33030cccc3300ccccf33
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1075992677
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffb03330f83fd3008cfe03040fc0ff03f000c0cf000f03c1
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1079192677
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffec0ccc3e0ff4c0233f83c10ff00c100f003033c03f003f00fd
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 8832688677
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00fcc3f3333308fc2c0cf0f3
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 8832704677
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3023c080c10334c023cc003c00c0c300cc033c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00fcc3c0cfcccc0f30f08fc2c0cf0f3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 8832712677
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080cd3008f0200f033c00c0c303cc00c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00f0c3f30fcccf0f33f0b0330ccc00f
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 8832784677
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c103f4c023cc003c00c0c300cc033c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03f30f033f3330f08fc2c0cf0f3
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 8832792677
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33083c203f4c023c0803c0cf033000c0c303cc00c1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf0fcf3f3c0cf333c3cf00f
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 12691840677
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc23008f02330833c00c033000f00c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00fcc3cf33c0ccc33cccf0f3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 12723840677
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f03330cccfe30f80fe3ff8c0203043c103f00300fc003c0ff0cc2
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 15232688677
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc8040005dd12015d1a39ce7c174680039f05d1a01ce7c1746ce739f0011739f2f4000272ee5c4011639f2f40002000058c0000000060178d80001800001cbba240045807cbe0
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22e839f1b7c8ba4e7c6df22f0000369c045cf97a3a22cc000120c8ba007c6df011600270688bc0003e6d01160000c088ba0e73e3500093e5dcb48ba0073e3522e939cf8d40458f97a3a
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553219885) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139f073e007c9f2e3e5e7398e7300e7cbb80018000), (unpackWindows 5 3 5 0x117822e8022c0020000), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553219885) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 15232704677
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0bc02c334c020c080c1c30403c00c0c3030f00cd
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f3c0fcfc2ff083c2330bcc2cf0b033
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 15232784677
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c0230f00c100c0c3000f30c1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcfc2f3083c2cf0bfc2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 21632656677
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f0f34c0233080c1003403c00c0cf000040cd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21632688677
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c10f34c023fc003c00c033033c033c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21632736677
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1f3c003c00c303033c303c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fcc02330bcc2cff4ffd33f7cfd0ff7ffd
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 25491840677
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38f023308fc20cf00c100c033000f0c02
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff3f3cccf0f333ccff3
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 25523840677
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03333cc3fe30f8cfe3ff8c0203043c103f00300fc003c0ff0cc2
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2503040677
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf303b03333cc0c1c3040fc00c003cc004c02
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 2535040677
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f00fc00c303000f30fc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf33008c3ec0cfcf3
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 3776648677
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd00c003c0304c02
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 3776656677
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc02c0cccf3030400d00c003c00040cd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3776672677
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f03040cd00c003c0004c02
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3776688677
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330700010030700c1000f0033c000c00330c0cc3033c
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cf0c3ccc00f00f3c30c23330400cd0c008c033
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3776728677
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0203f70fd030403000f0c3cc307c02
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 3776736677
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3c3f4c02c0cfcf3
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 3776752677
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc0cccf3303f0c103f700100c003c0304c02
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 3776784677
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cc3c2c0cc00f300803d03f400100c003c03040c2
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 5075840677
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30433cccf00c1ccc003c00c30300cc303c
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe33083c23f08f020008c020c080c2
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f3c3cccf3c0cc33303383ce00cf333
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30f3fcc00fc03f30f
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 5091840677
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3c0fe300bc02030403000f0c3cc3070fe
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 5107840677
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f03333cc3fe03f8cfe3ff8c0203043c103f00300fc003c0ff0c3e
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 8896648677
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080c10334c023cc003c00c0c300cc033c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 8896656677
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x10e3096504de0439425940b4c50e5096502d30e31e00001b240000000000c00000400000b0c0000096504c40000425940b4c
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x439941350c4439425c5ce2d50e50971738b400006504c4010042c025c5e00e50b009717800000000031004000425c5ce2d
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355744181654392) c322tll c322tlr
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x38c78025941bc42e000025c6750b800009719cc79b0002591b79b180000240c010b0002591b00010025940bce50b0096604231e6c00001808010b0096604250e30000979c4010e00970c5d39438025c3174438c00025e710042c0000180842c600000903
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251849987118129) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x25c009649650000240000), (unpackWindows 12 3 6 0x38c78c79b50e50439439438010e50e30438c3942c010b000100000), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355744181654392) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251849987118129) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 8896672677
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc20334c023c0803c0cf033000c0c303cc00c1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3f30fc33cff3003ccf3cccf0f3cfcf00f
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 8896688677
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080c10334c023cc003c00c0c300cc033c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8896704677
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f083020334c023c0803c0cf033000c0c303cc00c1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 8896712677
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c0ccf020334c02330803c0cf033000c0c303cc00c1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 8896728677
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfcc003c30f033000c0c30f0c0f30
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02f3f4c02f0080fd3cf3f3c0304cfd
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cccf0f333cffc2330bcc23f0b033
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f30f3fcfff3c03f0cf
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 8896752677
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc203f4c023c0803c0cf033000c0c303cc00c1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3cf0fc33cff3c03ccf3cccf0f3cfccc0f
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 8896784677
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33083c203f4c023c0803c0cf033000c0c303cc00c1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f3f33fcf0f3c0cf33333cf00f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8896792677
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc203f4c023c0803c0cf033000c0c303cc00c1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf0fcf3f3cccf0f333ccff3
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 10179840677
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc073010ff00fcc3f33fc00f03f0cfc00f000c3030c3c303c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfc0cccce3f38cf3300b3c13f04cc103070c10f04c0e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 10186240677
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc33f000c00f0c3c003c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002cf04fc1000b0c1cc04f0103043c1
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3ccf3c0cc0f3c3cc3f3
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10189440677
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf33ccfcec0cf00f3038fc130083c1c304cc1cf04cce
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 10195840677
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f30f000c303003c03f0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc073fc03f30fc0ff0c01
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08c02330b3c1c304cc10f04fc1
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3ccf33338fcec0cf00f
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 10202240677
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf30f00fc333000c303003c33f0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00b3c133043c13f04f010304301cff0c01cc070c1
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccccecc38f0e3f3b00e3038fc23c08cc2003830e
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 10205440677
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333ccfc003cc0f00f0c3c033000c3030ccc03f0
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f010007001c3f03fccff0c01
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3b0333038f0e3338f023308fc10f073c13008fc2
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c30fcc3f0cf3fcc00fc3cccf3cfcf00f
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 10227840677
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f03333cccfe3008c3e3ff80c10ff030100f003003c03f003f03c1
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 10234240677
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300830103043c100f00fc00c00f00fc03fc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3033c3fe30f80fe33f8ffe
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 10237440677
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc0c0403c00c00f00fc00fc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf3033cffe3008c3e33fb033
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 11456640677
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f333cc3f3300830200c003c0307033
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15299840677
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3f00c1c30703c00c303000f0cfc
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3300bc0ec0cfcf3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 15303040677
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc0203070c1f3f003000f0cfcc007c0e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 15306240677
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ffc0307cfc00c003c33f0ffc
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380cec33b00ec008c02003bc0e
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c343tll c343tlr
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3c3cccf3c0cf3ceff3803303cc3f3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
