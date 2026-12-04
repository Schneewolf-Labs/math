import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c215M : Machine 4 := unpackMachine4 1423845337
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303b00333c40f1c3c400c00c303000c7cf1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1423845537
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403c00c00f0c3c0031
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00f00f033ccceffc4c32303bcce
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2703893217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303b003f3c70f133c403100c303003c400d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2703973217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403100c00f0c3c00f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00f00f033ccce00f4c32303bcce
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 7823853217
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc0c3fcc38c003f030c330eccc383032ff3c7000d0c038f30e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7823861217
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3000c43310cc333000c0c30f0c0f30
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d03370cd003700d33c7cf10fc430d
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e3c3bf0e33c8ff20f34c323cc8c0e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcf0f00fc00f303c30f30f
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 7823869217
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c40310cc70f13cc0330ccc0c3000c3030f0c3f30
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f23cc8c320cc80f20f34ccdf3340cd003430dc334032
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0030f380ce3338fce3c3830ecc38c0e003b00ef03bf0e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 7823877217
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fcc00310cc4330ccc0c3000c3030f0c0f30
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ccdf3343cd0c340cdf3c43f100370cd
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0cfce000f0033c3bf0e3fc8c0ef038cce
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc30c3c3cf0c30f
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 7823893217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130cc3c330c00c40330000c0c030f00c30330
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7f0f10c3c730f13c3c40cf1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0c038f00efc03b000dcf3c4fcf1ff3c43032
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033fc0c30033fc0033cc3bf30e3000cc0c3
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7823901217
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1170ca04000558c281000b58baaa0aa400002810000000ca04002822eaa8016e08baaa0000562e18000000000600000322e180015403bb280002b22eaa8
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb750012df10155564b7c4aae45d5945000b17559740550012df1000a7766ea4aae00009450000eab185400045d5615bab80002474aae3aac945
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61522561) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab7175632805b80ee5662ab6000232aead80008ca2ab6eab2328002d62e50e000aeab22c8002822e50e520a0000e08002800050e000ac8b9438002c5d58b2
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55559176f0154eac5dbc0553ab1e3b01540045dbcb75001176f2dd4001f8ec0550011e3b2a90001dc5c00055917170000eac5c5c0555591e3b
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014787) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878563825) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11755d58d591002358b9917022e01dceab00038000), (unpackWindows 6 3 5 0x5b96ea015455200028000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61522561) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014787) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878563825) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 7823917217
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf3030cc003f000fc0c33cc38330eccc383032ff3c7000d0c03bf30e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 7823949217
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3000c43310cc333000c0c30f0c0f30
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f403d33c7cf10fc433d
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38f0efc38cce3fc8c0e30c8f3233cbc0e
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00fcc0f0c3cf0f30f
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 7823981217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf100c433103c73303cc3c3000c0c300cc3f30
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdffc403d0fc73f13fc433d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccef038f0efc38cf23fc8c323ff7ffd3cc8c0e
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cfc30f3c3ff3b003cc0f00f
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 7823997217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc0c3fcc38c003f030c330eccc383032ff3c7003d0c038f30e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 9103853217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320c3730d0fc40f1c3c73f1ccc4c310cc43f000c00f000c4f31
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33f00f033cccf3f38c0e3338ff233cbcf2ffcb003
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 9103893217
noncomputable def c230tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aa40000281ec900000a04b757dcccc0000000006000007dcc1800155f733302f757dcccc0
noncomputable def c230tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdeee666ea405bb999ba92deee666ea40029feeba90001ffb985405500eeda1876403bb684002b999ba9
noncomputable def c230tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60306049) c230tlll c230tllr
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x920a0000e0aea87fee675520a0000e0aea81fee675baa00fb99d4aa81fee6752aa1ffb99d550e80f4bc9543a7fbaf2550e8014bc92aa07fffae6ea8001feb92aa003ffae6ea800ffeb9baa07fffae4aa803ee675
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732292054713) c230tll c230tlr
noncomputable def c230trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ff73159a1db8000fd2876e001ff4805b80fffba000bf731438aad8007fbaecb6001feea1db80fffba
noncomputable def c230trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec90001dc5e1d900004032a90001dc5d50e80ff97ebdeff73159950e800097e543a001e5f80550000403
noncomputable def c230trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789197931878) c230trll c230trlr
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8764001e9fc05500ff76f876403fddbc0029fff75f543a007dd7d50e80ff75f543a7ffdd7cb757fee833bdd47fba0cc0557fee83301547fba0cc05503ee8332dd40fba0cef7503ee8332dd47fba0cef757fee833
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2325993228831) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1fff01fe007fff71fee07ddf7300038000), (unpackWindows 14 3 5 0x150edef72dee02de1d95d502aa17ba8b7500aaec9055200028000), c230t⟩
theorem c230tlll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlll.values = true := by
  decide +kernel
theorem c230tllr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tllr.values = true := by
  decide +kernel
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60306049) c230tlll c230tllr (by decide +kernel) c230tlll_closed c230tllr_closed
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732292054713) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trll.values = true := by
  decide +kernel
theorem c230trlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trlr.values = true := by
  decide +kernel
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789197931878) c230trll c230trlr (by decide +kernel) c230trll_closed c230trlr_closed
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2325993228831) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9103973217
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x520a0000e08002800050e015403baa840029eee9a9000b77426a400039a32810000ebb9a54aa40000281000000006000005dcd1800000000ca040005eee695
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ef774f015403ddd5c0553aee83701557bba0dc002ddd774f01677bbaf0805500004032aaa001eee805980f7bba0166ebbaf08aa40007717
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769447182) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3def775c07bdeee75dd77340038000), (unpackWindows 4 3 5 0x15455200028000), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769447182) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 10383853217
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b00fb7c100112aedf04aa400002810000000ca04004332c81d0220c9576c00884a55db000000000600b680007db0022009576c00885599db0
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x878252aaa021ec94aaa80004aacca22d9e004aaa8087d592aaa0000ccb0e08002800050e016c03b21940044aac865520a0000e0805500ecca2
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1127462849) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa400076170001566585c05500004030001961d00c0005599403021ec9555b8087ca5556e000b2ab3368b67800756e021e09555b8087d59956e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x43d52ab259d0f5025295743d4c94a55d0f54a52957001129558fd0f50012957000a7666cac05b025563f0010c9558fd0f55592957
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089423665439) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36450937514) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2accca5564aa0956529325204a55648009332c955803b00038000), (unpackWindows 8 3 5 0x16c5b3c08780aa2a9000200028000), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1127462849) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089423665439) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36450937514) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 10383973217
noncomputable def c233tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00c43ff0cffc30ff030fc00ff033fc03cf0c33c0ccf0303c00030003c300f0033c33cf0
noncomputable def c233tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf43ff1cffc70ff1ccfc40ff133fc4c3f100fc703f1c03c70331c3cc400f1c33c433f1
noncomputable def c233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c233tlll c233tllr
noncomputable def c233tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff40ffdc3ff703fdc33f403fd30ff4cf3d03cf70f3dc0cf40c3dc30f4033d30cf700fd
noncomputable def c233tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f32c3cc8cf323ccc83332cccc80f32c0cc8fc3200cc83c32cc0c8f032cf0c8c332
noncomputable def c233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c233tlrl c233tlrr
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c233tll c233tlr
noncomputable def c233trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33b30ce3c3383f0e30c38330e0c338030e0c0383c0e0cfc8ff320c3c83cf20ffcb030e
noncomputable def c233trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330cc0c30330c00c330c0ccf03c030cc003cff38ffce3cf38fcce0cf3b33ce0ff38cc03
noncomputable def c233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c233trll c233trlr
noncomputable def c233trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033f00cf3033fcf0ff0c3ccf0f0033fcc0ff003ccc0f33f0c3cc3cf30cc3c33003cc30f
noncomputable def c233trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcfc3f3ccfcff0f3f03cf30f3c0fcfcf33fcccf0f33f0ccfcc33c0ccf3333c03cf
noncomputable def c233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c233trrl c233trrr
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c233t⟩
theorem c233tlll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlll.values = true := by
  decide +kernel
theorem c233tllr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tllr.values = true := by
  decide +kernel
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c233tlll c233tllr (by decide +kernel) c233tlll_closed c233tllr_closed
theorem c233tlrl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlrl.values = true := by
  decide +kernel
theorem c233tlrr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlrr.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c233tlrl c233tlrr (by decide +kernel) c233tlrl_closed c233tlrr_closed
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trll.values = true := by
  decide +kernel
theorem c233trlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trlr.values = true := by
  decide +kernel
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c233trll c233trlr (by decide +kernel) c233trll_closed c233trlr_closed
theorem c233trrl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trrl.values = true := by
  decide +kernel
theorem c233trrr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trrr.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c233trrl c233trrr (by decide +kernel) c233trrl_closed c233trrr_closed
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 11663845217
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0c0f3033c0cc3230380f100c0031c3c7003
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 14223845337
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1c00c400f1c03c4000cc0030c030000c30030f00c0300c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00fffc038c003f000c300ecc03bf0f1cc3c4f0f10c0c8f00e
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 20623861217
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc40313fc3ff00fc003033c3cf0cfc00f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff03ff0ffc00cfceff3b03f3338c323038fcd0f373cdff37cce
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20623869217
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ff10f373f103c70f10fc4ff1
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceff34c32303b0ce
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3b00300fc0ff
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 20623877217
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff003c0ff0ff3f38ccef338c323f37fcd303bfce
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 20623901217
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29df7aa9000199b1854000473361500013630a0400000032810001178ca04000666c281000b38e66a005a80f99a8000ac8e66a00004e2f18000000000600000322f180015403bee80aa40000281
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556671cbf2d54001f2fc0554d91cbf00013645e5c05500004032a90001de5c0006671797000b1cce2c8002e66c8b2000a7cce2c8002b22f50e520a0000e08002800050e000b38bd43805a80ef55e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703805013) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e39647203e63999f33cce33646717b22f01df99b00038000), (unpackWindows 5 3 5 0xb5015455200028000), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703805013) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 20623909217
noncomputable def c240tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc0cff00ffc00ff0ccfc0f3f0c3fc0c3f000fc303f00f3c000300c3c330f0cf3c033f0
noncomputable def c240tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30034000dc00343ff1c3fc4cff1cffc703f1c03c70cf1c3cc70031c30c70331003c40ff1
noncomputable def c240tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c240tlll c240tllr
noncomputable def c240tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3703cd30f370ccdc03340ccd00f34cf0d03c370f0dc0c370c0d33034030d30c3400cd
noncomputable def c240tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332cf0c80332330c80c32c30c83c320c0cb0032300cb3fcd33f343fcd000cb3032
noncomputable def c240tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c240tlrl c240tlrr
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c240tll c240tlr
noncomputable def c240trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c380f0ec3c383c0e0ffc8300e0cc383cf2cfcc830f233cc8333203ccb0f320fcc833f2
noncomputable def c240trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c30030f00c330c0cc0033300ccf03cff38f3ce0ff3833ce0c3383cceccf38ffce
noncomputable def c240trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c240trll c240trlr
noncomputable def c240trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f30cfccfc303f0f0fc3300ff03c3cf30c03c33330f30c30330f0cc30f30cc3c3
noncomputable def c240trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff33ff0cff333ffc0ffc03fcc0ff033fc03ff
noncomputable def c240trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c240trrl c240trrr
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c240t⟩
theorem c240tlll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlll.values = true := by
  decide +kernel
theorem c240tllr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tllr.values = true := by
  decide +kernel
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c240tlll c240tllr (by decide +kernel) c240tlll_closed c240tllr_closed
theorem c240tlrl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlrl.values = true := by
  decide +kernel
theorem c240tlrr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlrr.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c240tlrl c240tlrr (by decide +kernel) c240tlrl_closed c240tlrr_closed
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trll.values = true := by
  decide +kernel
theorem c240trlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trlr.values = true := by
  decide +kernel
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c240trll c240trlr (by decide +kernel) c240trll_closed c240trlr_closed
theorem c240trrl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trrl.values = true := by
  decide +kernel
theorem c240trrr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trrr.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c240trrl c240trrr (by decide +kernel) c240trrl_closed c240trrr_closed
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 20623917217
noncomputable def c241tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0c33c0ccf00f3c0f0f0000c030f0cc3c00cf0
noncomputable def c241tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc03ff0cffc033f000fc303f030fc333f0
noncomputable def c241tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c241tlll c241tllr
noncomputable def c241tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff10cfc733f103fc703f1003c700f100fc4c3f1
noncomputable def c241tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcd0cf3733cd03f3703cd0ffc73ff100f34c3cd
noncomputable def c241tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c241tlrl c241tlrr
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c241tll c241tlr
noncomputable def c241trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccecc338f0ce0f338300e0ff373fcd0c0c830ce
noncomputable def c241trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033ff38c00303c0c3fce0cf3b33ce3cf3b3fce
noncomputable def c241trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c241trll c241trlr
noncomputable def c241trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc3cfccf3ff3cffc03f0fc0f3f03300fc0f3f
noncomputable def c241trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffccff303ffc0ff333fcc3ff
noncomputable def c241trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c241trrl c241trrr
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c241t⟩
theorem c241tlll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlll.values = true := by
  decide +kernel
theorem c241tllr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tllr.values = true := by
  decide +kernel
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c241tlll c241tllr (by decide +kernel) c241tlll_closed c241tllr_closed
theorem c241tlrl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlrl.values = true := by
  decide +kernel
theorem c241tlrr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlrr.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c241tlrl c241tlrr (by decide +kernel) c241tlrl_closed c241tlrr_closed
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trll.values = true := by
  decide +kernel
theorem c241trlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trlr.values = true := by
  decide +kernel
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c241trll c241trlr (by decide +kernel) c241trll_closed c241trlr_closed
theorem c241trrl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trrl.values = true := by
  decide +kernel
theorem c241trrr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trrr.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c241trrl c241trrr (by decide +kernel) c241trrl_closed c241trrr_closed
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20623949217
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fffcec00c0fff338c0e333bffdcff4ffd30c8fce
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 20623981217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fffcec00c0fff338c0e333bffdcff4ffd30c8fce
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 20623989217
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13ffc300310ffc30ff033fc33ff03cfc033f0ccfc303f0000c003f030fc00ff0
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff2cfff4303233ff40ffdc3ff43ffdc0ff73ff100ff4cff103fc70ff10ffc4c3fd
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc33ff38c0030ff3b0fce33f3b3fce3cf3833ceccf3b3ff233fc83ff20c0380fce
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff03ff00ff303ff3fc333f0c3fc3003fc03ff
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200643) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200643) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 20623997217
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff03ffc0cff003fc30ff00ffc033f0ccfc303f0000c003f030fc0f3f0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffd00ff703fd30ff4cff10ffc40ff1003c700f1c3fc73ff1
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3c3f0cffce0ff3b3fce3000c33ceccf3830320fff73ffd0c038f3ce
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff0ffc0fffc3ffcc0fff03fc00ff0ff0f3fc3c03fcc3ff
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21903845217
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c003103c4cf1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00f03f03fccce30c8c0ef03bcce
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 23183973217
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0ffc73ff1c3fc700f103fc4cff1c00c43ff0cffc30ff0000c00ff033fc000f1
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff2c3fc8cff23cfc833f2ccfc80ff2c0fc8303200fcb0ffd30ff40ffd33ff4c3f2
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc303f0f0fc33ff383fcecff38c003c3f38f3ce03f3833ce3ffc8300eccf38cfce
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffff3ffc3fffc3fffc3ff03ffccfffc0fffc0ff00fff00ffcff0c00ff303fcc3ff
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 24463893217
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7c330c00c400f100cc30330000c0c030f00c0c330
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1cc3c4f0f1fc3c4ccf1
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bf00e0cc3b330e0c0c8300ec003400cdc0334f00e
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc3c3f0f0c00fff030c03c33000fc0033030f03c3
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 205765217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c002303bc0ec3c4cf100c303003c7cf1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 205973217
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaaac9b26a0aaab26c9a872aac9b26a1ca7326c9a8000ac9b26a0aa7326c9a8aa9cc9b26a1caa820c9a8aa9c08326a0aaa820c9a82a9c08326a000000001800000c9b0600002820c9a8729c08326a2aaa820c9a8
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x155064d9554e50010655555400419555554d93ab90155364eae54e54d93ab9015400419554e54193ab955540042ae40554193ab90154001aa840004d832810001064d8540004d9361553940042ae55554193ab9
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aaa0831539ca7020c54eaa9c083153aaaa8000842aa9c0002109caa80008422a9c0831538aaa800081a000a0001438002b26c50e5555364d95555541936550155364d9554e54d936552a900000c09ca70000842
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5555364dccc0554d937335395364dccd4e5419373355540041ccc05541937335555064dccc055000040372aac9b153aaaab26c54eaa9cc9b153aaaa820c54e2a9cc9b1539ca7326c54e2aaac9b15394e50010733
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969915741518) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435930015317) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26c9c1930020c9b01060000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969915741518) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435930015317) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 7885997217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c000f0c03b30023c008c003c0008c00d0c0343031000c0c031003c4c002
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 20685997217
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc4000d33cc43c3103cc400f1030c4c0310c0c430f0000c000f0000c4cc31
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0080c020c00b00023000b300200f340f0d33c34cc0d0c0340c0d0f0340002
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0b33c200f0b3f023fc0b03c233c080f02c3c0b3c02330083c023f0083f02
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f330fccf030f00c0f03000fc30030300c00030f03830ce3000ccc03
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
