import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c159M : Machine 4 := unpackMachine4 14328701217
noncomputable def c159tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c41455ae68003c2500018828a040000007515000105414540000003281000003a8a04ada800018000000000601cd48000180736a00006000002a0a281
noncomputable def c159tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xadb826a835736e09aa0d4ad7026a835735c09aa0d6ed7026a8352b6ea82a0d5cdbaa0a8352b5ca82a0d5cd72a0a835bb5ca82a0d6edbaa0a835
noncomputable def c159tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715171893) c159tlll c159tllr
noncomputable def c159tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae6cd50bb96ddb3542ee5ae6c150bb96ddb0542ee4056cd50bb9bb5c01e20d5b768007bb9000a01e20d4ad70078835735c01e20d4056c150bb9
noncomputable def c159tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56cd5055d6b9b3541574056c15055d6b9b0541575b76c15055d6dda004eee40568003c556b9a3c42ee5b768f10bb96b9a004eee5ae68003c55
noncomputable def c159tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23235464121) c159tlrl c159tlrr
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220020045877) c159tll c159tlr
noncomputable def c159trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b5d3541aa9cd74d506aa2b5d0541aa9cd741506aa000b3541aaaedb800099e000a001daa8002800038e6b9a004d575b76801355dbb5c0000e38002c1506aa
noncomputable def c159trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xadb826a6c2736e09a9b0aedbaa0a6c2735c09a9b0aed7026a6c2bb5ca829b08adbaa0a6c22b5c004daa9cd700136aa735ca829b09cdbaa0a6c2
noncomputable def c159trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686884522) c159trll c159trlr
noncomputable def c159trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x568000a9f6b9b0541caeedb80009ce2b5c000db89ae6800048f735c000273aed700009ce2b6e01e1b09cdb80786c2bb6e01e1b09cdb80009ce
noncomputable def c159trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae68000acf6dda000dd8c056826a7436b9a09a9d0c05680787436dda004dcac056aa0a7436b9b3541cadb76cd5072b6b9a004dcadae6aa0a743
noncomputable def c159trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887303960363) c159trrl c159trrr
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220020045506) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887316542813) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3c00131e2135420a8026a5414001c0018000), (unpackWindows 11 3 5 0x176ddcdb95b7bb5ce6b8ad736ed6b9a02b40028000), c159t⟩
theorem c159tlll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlll.values = true := by
  decide +kernel
theorem c159tllr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tllr.values = true := by
  decide +kernel
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715171893) c159tlll c159tllr (by decide +kernel) c159tlll_closed c159tllr_closed
theorem c159tlrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrl.values = true := by
  decide +kernel
theorem c159tlrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrr.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23235464121) c159tlrl c159tlrr (by decide +kernel) c159tlrl_closed c159tlrr_closed
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220020045877) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trll.values = true := by
  decide +kernel
theorem c159trlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trlr.values = true := by
  decide +kernel
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686884522) c159trll c159trlr (by decide +kernel) c159trll_closed c159trlr_closed
theorem c159trrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrl.values = true := by
  decide +kernel
theorem c159trrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrr.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887303960363) c159trrl c159trrr (by decide +kernel) c159trrl_closed c159trrr_closed
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220020045506) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887316542813) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14392701217
noncomputable def c160tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b568003b25755a000ec94000415051500016828a04000000751500003b414540000003281000003a8a05ce4800018000000000602ad480001802b6600006000002a0a281
noncomputable def c160tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x73ab682a0d400280768352b6b682a0d6adada0a8356bab682a0d5aeaaa0a83573aaa82a0d4adaaa0a835739c000ec94002aa0a835ab6aa82a0d4002da0a835
noncomputable def c160tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848715000613) c160tlll c160tllr
noncomputable def c160tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b682aae5b56da0aab9ab5ca82aae5ae72a0aab9739ca82aae5b56aa0aab9755aa82aae5cea8076835ab6a01da0d5aea8076835015aa82aae4ad72a0aab9
noncomputable def c160tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d5b0541555d56c150555739c01daae40568003b4d015b0541554ad70076ab9ab5c01daae5ae75a0aab92b5d682aae6ad75a0aab9739d682aae5ae70076ab9
noncomputable def c160tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016178907833) c160tlrl c160tlrr
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745848399925) c160tll c160tlr
noncomputable def c160trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280076aa000b0541aa9ce70ed0555ab5c3b41555ae70ed0555000a0000e39b568ed0555755a3b41555ce74150555ab5d0541555ae74150555015a3b41554ad70ed0555
noncomputable def c160trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755a000123dae7000048f73aa3b41aa9aea80036da73aa000db68ada8ed06aaab6a3b41aa9ceac1506aaab6b0541aa9aeac1506aa000a3b41aa9aea8ed06aa
noncomputable def c160trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916401322) c160trll c160trlr
noncomputable def c160trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9ca829d0dce72a0a743015aa829d0db56aa0a743755aa829d0cad70ed072bab5c3b41caead7415072b015a000267cad7415072b739d0541cadce70ed072b
noncomputable def c160trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab5c000dd6dce7000375b6b9c01d9d0dce700767432b5c000dd6c05680767436d5a01d9d0dae75a0a7436d5b6829d0dd56da0a743739d6829d0dd568076743
noncomputable def c160trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314081603) c160trrl c160trrr
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153940111) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744976876885) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b420a85a0a5414001c0018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c160t⟩
theorem c160tlll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlll.values = true := by
  decide +kernel
theorem c160tllr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tllr.values = true := by
  decide +kernel
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848715000613) c160tlll c160tllr (by decide +kernel) c160tlll_closed c160tllr_closed
theorem c160tlrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrl.values = true := by
  decide +kernel
theorem c160tlrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrr.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016178907833) c160tlrl c160tlrr (by decide +kernel) c160tlrl_closed c160tlrr_closed
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745848399925) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trll.values = true := by
  decide +kernel
theorem c160trlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trlr.values = true := by
  decide +kernel
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916401322) c160trll c160trlr (by decide +kernel) c160trll_closed c160trlr_closed
theorem c160trrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrl.values = true := by
  decide +kernel
theorem c160trrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrr.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314081603) c160trrl c160trrr (by decide +kernel) c160trrl_closed c160trrr_closed
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153940111) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744976876885) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 14584701217
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d00cc400f1000340c0d
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0f0c830f20f3c8ffcd3c334fccd3cf343032
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfcff033c00cfc033cc0cf03f
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14648701217
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d003340c0d000c40331003c4330d
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c162tll c162tlr
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfcff033f00cf3033c0fc3c3e0f3c8303e0f0c8f3cd3ff3430320c3c8f003
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14712701217
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc334f0cd0fc34330d03c3400cd030340331003c400313ffc3fff0030c4030d
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f8f0030f3c83f320c3c8303e0f0c8ffcd0c0c8f3cd3f33433cd0ff343332
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fcf3c33ff0cf0c33cc0cff033f30cf03f
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14840701217
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d003340c0d000c40331003c4330d
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c164tll c164tlr
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfcff333f0ccf3333c0fc3c3e0f3c8303e0f0c8f3cd3ff3430320c3c8f033
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14904701217
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d7800742d2b5e8a410b40000ed04150000001d05400022904152b5e001d0b400000e828100014820a056d9800018000000000600ad980001800000000ca040005a08281
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb6d208a3d015b68228f5eb680e8a3d6bd601da0d405680e8a3d015b48228f4002c1148356bd704520d40029d148352b5e3b410b56d78ed042d6bd674520d40028076835
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569712571437) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af5800038e000a001da896d780035d95b5f6821744ad780035d9000a0000e38ad7d2085d15b5f4821744ad780e85d1015a000ed35eb68003b4d5b5e03a1744ad7da085d1
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a01d9f0deb680767c37ada7451f0c056c1147c37adb0451f0c056800099f7ada000267c0028ed06a2000a8a41a89af5a2906a26bd63b41a880569d147c3
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852607329954) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110668180029) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1da08a1d141da08a42d04520801d0001c0018000), (unpackWindows 7 3 5 0xb6bcad7bd6d015ad7ac0028000), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569712571437) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852607329954) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110668180029) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14968701217
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b414540005a0a2810000001d45400042905150000000ca0400000ea28100000000601ed480001802b660000600000520a281
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15b0a428f400280768352b5e01da0d5ed78076835000b68520d4ad7da14835000b48520d4ad7d2148357b5f48520d5ed7da14835
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852875750181) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b5e3b41b480028ed06aa2b5f0a41b49ed7c2906d2000a0000e3800280076aa015a3b428f5af68ed0a3d015a000ed34002c2906aa
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6bda01d9f0c056da147c36bdb6851f0c05680767c3015a000267c056d2147c32b5e000db69ed780036da6bda000123daf6d2147c3
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119447676626) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852945533501) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed685290a0ed08520001c0018000), (unpackWindows 6 3 5 0x1ed795af6bda02b40028000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852875750181) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119447676626) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852945533501) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15032701217
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef78003b25000b4a520d40000ed05150000001d45400052905156bde000ec9400000ea28100014828a04ad9800018000000000601ef480001800000000ca040005a0a281
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af78ed4a3d7bde3b528f40568ed4a3d6bdf6a528f5ef7da94a3d2b5e3b528f5ef7d294a3d015b6a528f4ad7d294a3d000a01da0d4056d294a3d6bdf4a528f4ad7da94a3d
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766068789) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56da947c3015a01d9f0c056800099f6bde000123def7800048f015b4a51f0c00280076aa000b4a41aa80568003b4d6bde01da8f5ef78076a3d000a0000e380028ed06aa
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b5e000df6def780037db7bde3b51f4daf780767d37bde01d9f4def7da947d32b5e3b51f4cad7da947d36bdf4a51f4def7d2947d36bdf6a51f4daf78ed47d3
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745129199571) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745043094077) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x761da96a5294a0ed0a520001c0018000), (unpackWindows 6 3 5 0x1ef7b5ef2b5e02b40028000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766068789) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745129199571) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745043094077) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15224701217
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd3f33400cd0c334f0cd0cc340f0d003c40c0d00c343f0d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0f83f320c3c83cf20c0c83c323cf343fcd3ff343332
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcfff33c0fcfc3f3c3ccfcf33f0ccf3333fcccf3f3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15480701217
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b0a04000328c2812c64ca31fa0b1b80002810000000ca04b192d6b7b02c64c5adec0b19000b7b000000000600a7400001802c6405adec0b19518b7b0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162b5bf324058b16fcc9000ac5b2914002d19aa45016205bf326372816ca1db94e000f284b1bad946150000002d8540002d946150000cd51854002ad6ca45
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111723137) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab6522c8002b3548b2000a0001638a7c800058e000a002e2c8058b16b6650163462d994058816b6650162ca33576e53800b6650162b5ad9963728000382
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58b16c9530163466a54c0588000baf016205b254c058ad6c9532c73462d6f8b1cb28c5be2c7205ad6f8b1cad6b5be2c72c5ad6fae538000403
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564701118) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23842061513) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x519a66a8b651946316c5ad805b28c5b16b5ad605ac0058000), (unpackWindows 6 3 5 0xb1b80b1b94f1b940028000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111723137) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564701118) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23842061513) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 16120701217
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c6e0000a04b19b1ef7e02c66f7bdf80b19e28c7e82c6601bdf80b19d18f7e000000000600a7480001802c66000df80b198def7e0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa37e291400033546158dca01e2876e538003c250000002d854b1b8f14615000005b0a04000628c2810001aa30a040003f14615
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001638058bdefc4d01638a3357637280003820163463f1340588defc4d000af7e2914002d19aa45016201bf134058b1efc4d
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x163466a74c0588df89d30162c7e274c058bdf89d3b94e000120c0588000baf000a3c522c8002bf148b2000acd522c805880789d3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135922) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723487301) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x519a7bf0c7e06fc007866a8fc5078a3def63de37be8c7806fc518002c0018000), (unpackWindows 6 3 5 0xb1b80b1b94f1b940028000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135922) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723487301) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 16760701217
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca30a040006a8c2812c64b651fa00000003281000005b0a04b192d6b7b02c6545adec0b19000b7b000000000602e7400001802c6405adec0b19328b7b0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58d16fcc90162ca3f324002b29aa45016205bf324058ad6fcc98dce000f284002ad6ca450000b65185400053546152c6e05b2874002d16ca45
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46613) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad948b2000b4d522c8002800058eb9f20001638002800b8b2016345ad994058b28b6658dce002d994058816b6650162b5ad994b1b8000382
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58d16c9530162ca6a54c0588000baf016205b254c058ad6c9532c72ca2d6f8b1cad945be2c7205ad6f8b1cad6b5be2c7345ad6fa3738000403
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564701118) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23804333405) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x65354d516ca516c5ad805b1945d16b5ad605ac0058000), (unpackWindows 5 3 5 0x163701631b9c0028000), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46613) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564701118) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23804333405) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 17400701217
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c66fc51fa0b19d1ef7e02c678a3df80b198f147e82c6601bdf80b198def7e000000000602e7480001802c66000df80b19bdef7e0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf7e2914b1b8078a1d8dce000f0940028df8a450000002d8540003f14615000005b0a04000628c2810001aa30a040005354615
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa002e2c80588f14d5d2c6e0000e08002800058e0162f7bf134058d1efc4d000b8a6a914058806fc4d016237bf134058e28fc4d
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58e29a9d3016237e274c058bdf89d3016347e274c0588000baf000afc522c8002d3548b28dce000120c05880789d3
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686901426) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757041733) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc53547e1efc0df800f14d51f8a0f14c51f47bdef78def00de002c0018000), (unpackWindows 5 3 5 0x163701631b9c0028000), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686901426) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757041733) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 18040701217
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000012a2812be004a9b80af8252a6e02be0a4a9b80af825296a82be0a4a5aa0af800096a800000000601f5300001802be004a5aa0af825496a8
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ea4b6f04057a54dbc1000a95624f4057812dbc1015e94b6f04afa8003b99000a94aa4f4000255251500018928a0400000095150000ac49454002a92a93d
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44343937) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2bee00252d8afb81294b6000a0025ea8002a5527aa000aac49ea8057a54955d000a0001238057a52955d2bea0025574057812955d015ea4a5575f5b800048e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57a92a84b015e956212c0578000aa7015e04aa12c057a52a84b2bee94a92d8afba92a4b62beea4a52d8afba5494b62bee04a92d8afa8000303
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754745250998) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489326165) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4ab0ac492a9292a4a5404a92a4a9294a5204a40048000), (unpackWindows 4 3 5 0x2bea02bc0028000), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44343937) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754745250998) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489326165) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 18680701217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5b693d00016c49454afa8003b1d000000254540005a4a28100018928a0400036d25150000000ca04af88ecd6d82be201d9b80af8b5ad6d800000000601f5380001802be366b5b60000012a281
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15f66da32c0578ed88cb015e0002a9c002db127aa2bea0000e0c057b5b68cb000a0025ea80578076c55000a0001238057d9adb45000a3b624f4057b5adb45015e3b36d14002b6d27aa
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765159741) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db166d9adb0076b624db48766d9ad6b5a00240018000), (unpackWindows 4 3 5 0x2bea02bc0028000), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765159741) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 20536701237
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf230fb0cdc3c40cd33cbf31ccc4f31f330030c030ccc0cc40f1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 20536701297
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10334ccc00c0cf03fc0fcc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3fc8c3ec0ff0ff
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 20536701337
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfccf230f8f3e0cc40f100c030c33300cd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 20536701377
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcc3e0cf8f3e03c40cd00c0ccc0cc4cf2
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 20536701397
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f103343cd3f3033100c00f033300f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcffe30f8f3e33fbc3f
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 20536701497
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf230f80f100c0cfc0cc40cd
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 20536701537
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc40f10fc43fc00c03f033f0ffc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe33c8ff230f8ffe
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20536701557
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3e33c8ff2f0fc0f10334ffc00c0cfc0cc43cd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 20536701577
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343f1033433100c0cfc3ff00f1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe3fc8c3e33f8ffe
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 20536701597
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f10334ffc00c03f033f0331
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcffe3fc8c3e33fbc3f
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 23096701217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fc3cd33c80f100c03310334ff2
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 24760701217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf23fc80f100c03300cc40cd
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 25400701217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203343cd33c80f100c03f00cc43f1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffe0fcccff
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 825021397
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334cf13fc430d00c433100c00cc0f300f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0cccf3efcfbcfe3fc8c3e30c8f3233cbc3e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1337501277
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c803e30f80f100c00cc0cc40cd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1337501297
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c8c3e003c0f100c00cc0cc40cd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 5241501217
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0334cf200c033103c4c3e
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 5881501217
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f03c40cd00c0c300cc4cf2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 14137501297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f33033100c0c303333331
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ec334cf2f3cb03f
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 18041501217
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad68a040006b5a2810000000ca05b59252a7e86d64a4a9fa0000012a2816d649525ea1b5925297a86d64a4a5ea1b5900097a800000000602b7300001806d6404a5ea1b59012a7e8
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b5b8009565036a04a5594006a55ad55001a94ab554006a92ad55036a04ab5740daa52fcc9036aa4bf3240002b5ad356d6e000f264000255ad35036a04bf3240daa54fcc9
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38165) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b5ca52a4be6d72a4a92f9b5ca5494be6d7294a52f9b5ca9294be6d7204a92f800280098aa6d7200252f8002800048e036aa4a55940daa549565adf20001239b5c81294be
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdaa92a96b036a956a5ac0da812a96b001a956ab1c006ab5aac7036a94aa5ac0006b51697036a0002e9c0000131697000aad6a3a9b5b80003030000ad45a5c0068009ac7
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710256874) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58692113765) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xad692ad292a4a5404a92a4a9294a5204a40048000), (unpackWindows 4 3 5 0x6d6e06d40068000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38165) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710256874) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58692113765) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 18681501217
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b59bdf87e86d6787e1fa1b5980787e86d663c3df81b59bf0f7e06d6637e1fa1b598def7e06d66f7bdf81b5980037e000000000602b7380001806d6601bdf81b59e1ef7e0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36b87bf1340da8f0fc4d036a01bf1340da8defc4d036af7bf135b5b8003c1d0000fc6b4d40006b5a281000004a8a04000635a28100000025454000635ad35
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6e0000e0c0000131697000a3c6a3a8002bf1a8ea000b8d6a3a80da8078d5d000a0001238006e1f8d55001a37e3554006bdf8d55001a3c6b55400280098aa
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36a3c6a7ac0dabf1a9eb036a37e27ac0dabdf89eb036b87e27ac006bf1aac7001b8d6ab1c0068009ac70001ad45a5c0da8000ba7001a3c6ab1c0da80789eb
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104142487) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58719272013) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc6b4fc6878d61f87bf037e003c3f0f1e1f87bdef78def00de00240018000), (unpackWindows 4 3 5 0x6d6e06d40068000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104142487) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58719272013) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 119109257
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc08c3ec3370f1033403100c000c03c4c02
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 119109277
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c08c3e000c0cd00c000c03c4002
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 119109297
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e000c0cd00c000c03c4302
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 119109357
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cf020c0b30230fb0cdc3c40cdc0c4030003003103c4c02
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 119109457
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030ff02cc08f0230fbc0203370cd03c403000f0c31c3c4302
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 119109477
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c330fb3023c0b00330080cdc3340f100c003cc3c4302
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 119109497
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333430cdcc3373cf1033c43cf10033430f130cf000f1300f00030300c0003c00cf330f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3cc00c00c3cc30cf33e30cf8333e3c0fb3ccd00c08303e00cf83003
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 183109217
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd000b0f100c003103c400d
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cc3e0c0b3023c08003
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 247109217
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc300f8c3e033403003c4302
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1591109217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80c3033403003c4302
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14391109217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e030c0cd00c0c3003c4302
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1783109217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334f3100c0331ccc7f31
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80c3c30ccc2cc08f02fc0bcc2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14583109217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80c3c30ccc2cc08f02fc0bcc2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
