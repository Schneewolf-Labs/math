import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part099
noncomputable def c213M : Machine 4 := unpackMachine4 3733464817
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3070010c07301ccc0f3000c30300cc0001
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0c3730d033400d33043c1cf0700d
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce003830e03380f2cf340320cc83f2
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cf38c333cccff3
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 5013464817
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13cc00c1c30433000c303030c3330
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320cc80cdc03430dcc370cd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce0c3b30e033800ec3c83f2cfcb00e
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cf38c333cccff3
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 15253464817
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc340cc1000340330000c030303c0c000c1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00ce0c0cc000e0c3340032003c8c00e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 16533464817
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc07f01f004001c0043013cc0330ccc0c3000c3030f0c3f30
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdcc37c0d0c37f0d00373c1ff07cc1c304cc10f0700d
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e0fc80f2c3cb3f20cc8032c0cb3cdf3343cdff37332
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f33ccff33cff3ce30cf0cecc380ce0f38f33
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1176664817
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3300c80ce03040300c0400d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2463064817
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c13cf04f0c1fc30433c1f03c000c1000c3c030303c300c1
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f2033c830f2cc3c8f0f2f0334003200037c00d303370032
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033f00cf000e0033b00cecf3c8fcf2333cbccf20f3cbfcf2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30ff0cccf00f00ccf033330ccff00f
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15263064817
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc03330ccccccce303380cce0c0cc0cf20cf3400320030400303c3c0fcf00003400ce
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1189465137
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff0c3c00c0c300fc00fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fe0ff803200340cd0f3403e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1205464817
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e0f3403203f83c100343f000c00f003040cd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1208664817
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c803e03f800d00c00c10f040cd
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 8898264837
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c00cf000c800f20c0cc0cc100034000c000c0033000304030d
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 8898264857
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0033c00f200c3400320c0cc00c103304000c000c0033000004000d
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 8898264877
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320c300c100c0330003000d
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 8898264897
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803300c833203c80c1003400c00c03300c3030d
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c3f33fcc0f30cccf3333ccc0f
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8898264937
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320c300c100c0330003000d
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 8898264957
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0033c00f200c3400320c0cc00c103304000c000c0033000004000d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 8898264977
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320c300c100c0330003000d
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 8898264997
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803300c833203c80c1003400c00c03300c3030d
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf0fccff33ccc0f333ccc0f
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 8898265057
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c1033043001c0004c00100304003cc00f30330000c0033030cc00001
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033c3033003cb00f20c03f030d30c34000d333043cc100c340032
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 8898265077
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3cfcf00c130f3c3c00c033000f033c
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233c833200c8c32f0c8f32
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0ccf333fcbff230cff33
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff03cf0ffc3cccf
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 8898265097
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320cf00c100c033000f000d
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 8898265157
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320cf00c100c033000f000d
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8898265177
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830d00c83320cf00c100c033000f000d
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3fccc0f30ccf3333ccf0f
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 8898265197
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc830d00c83320cf00c100c033000f000d
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf0fccff33ccc0f333ccc0f
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 10178264817
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00c8c3303040300c0400d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 21704664817
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0ff033803200383ce03343c1003400100c03f003043cd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 21707864817
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303fc0ce00c800e0f3800d03340c100c03f00f043cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 21711064817
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200340cd0f340c100c00f00fc03c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fcc3303383ce00cc0f3
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 21720664817
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f38c3300383cd00c80ce00340c10f0400100c03f00c040cd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 21723864817
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f343c100c03f0030400d
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcc3300380ce0f38cf3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21727064817
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce00f340fcd000c80fc1000c003f000304000d
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff033cc03f303fcc033300f380fce0c0cc0f33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 21736664817
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd0034c0dcf070c10f04fc13004001c0073f000c03f03fc00c1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff0ff80fec3fb3fe00f8032c0cb3cd33343cd3f3703e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 21749464817
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc0ff03f803200f83fe03343c100343f000c00f003043cd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21752664817
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303fc0fe00c803e0ff800d03340c100c03f00f043cd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21759064817
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc3f30ff803e03f8c330f3400d03340c100c03f00f04032
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22981464817
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc00d00c00c10f040cd
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 23013464817
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03200f8c330f0400d00c0c3003040cd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 5784817
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380cd00c83c100c00f0030400d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 79384817
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 143384817
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cd00c800e03043c100c00f0000400d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 207384817
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 271384817
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 399384817
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 463384817
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cd00c800e03043c100c00f0000400d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 527384817
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 591384817
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 719384817
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cd00c800e03043c100c0c3003c000d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 783384817
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030400100c00f0c3c3001
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc03200380cdcf04fc100370cd
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 847384837
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38033033403230c80c10f0400c00c00f0033000d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 847384857
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00c8c3203043c100c00f0033000d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 847384877
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00c8c3203043c100c00f0033000d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 847384957
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38033033403230c80c10f040cc00c00f00c0400d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 847384977
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032000c830320033403c1000340ccd33330c0cc033300cf0000c000f00033000c1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003cc0033300ccc0f30cc3b300e00c38000e0cccb33320c03b330e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 847384997
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0030403c10003403cc000c000f0003300fcc
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003300ccc3ff20c0c830f20cfc8000e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 847385037
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070fc03070c1c3c0c3c00c3c3003c00fc
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc32003b00ec334ccd3f0400d0334032
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 847385077
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040fc00c00f0c3c30fc
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330038c0e00cc03200340cdc334c32
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 847385157
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cd00c8c3203043c100c00f003f000d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 911384817
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc03200380330f0400d00c00f003040cd
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1039384817
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33033403200383c100c00f0030400d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1103384817
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33033403200383c100c00f0030400d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2447384817
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf003380033003c803cd000c8000e0003403c103f0403f0000c000f00030400cd
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 15247384817
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00ce000cc00f200f34003200038000d00f040fc100fc000300c0c000f00030400cd
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 16527384817
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400d30373c103070c10f04fc1
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec0c80f2c3c8fcd33343cdcf34032
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff3ce033b0ce0f38033
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1231384817
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000380033003cc000d0033400c1000c000f000f040032
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 287384817
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033403200383c100c00f0030400d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 927384817
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc03200380330f0400d00c00f003040cd
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 37784817
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e00340cd00c80c100c0c3003c03c1
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1324184897
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e003c0cd00c8c3203043c100c00f0033000d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 14124184897
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf803f033403230c80c10f040f000c0c30033000d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 108184997
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c0cd00c8c3203043c100c00f0033000d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 172184997
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c0cd00c8c3203043c100c00f0033000d
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 428184997
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c80ccd000c80c0d00f04000d003340fcc0333003cc033c00030030c000f00033000c1
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0303cf80303030f83ff2000f8033e0f3c83f320c3c833320f0c8033203cc833f2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 492184997
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e00c0c00320003400cd0c0c803010030400cc000c000f00300403c1
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 556184997
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320333400320303403c10003400cd03f300ccc00f300cf0000c000f00033000c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0303cf80303030f83ff2000f8033e0f3c83f320c3c833320f0c8033203cc833f2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 620184997
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c800320c0c800cd000340c0d0333400c100f300fcc003300030003c00cf00333003c1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c0c0300c0c0f3e030f8033e0000c3ff20f3c833f20fcc803320ccc80f320c3c8003e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 812184997
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f070cc03070f000c00f003330c1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccc03e0ccf333c334032003700d0334c32
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 876184997
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3400c100f0403cc000c000f0003300fcc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003e00ccc33f2000c830320c3c83ff2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1068184997
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd0333400c100f04000d0033003cc000c000f0033c00fcc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033e03cf803330cfc83ff20c0c830f20f3c8003e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1260184997
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc830320003400cd033340fcc0030400cc000c000f000f3003c1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc033303ccc0cf3000f8033e0f3c833f20ffc80f3e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1324185097
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00fc00c303003c30fc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c8c3200f80cd3f0400dc0370cd
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 14124185097
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c00fc00c3c3003c30fc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c803ec0f8ccd00340cdc334032
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 108185197
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c0cd00c8c3203043c100c00f003f000d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 172185197
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c0cd00c8c3203043c100c00f003f000d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 492185197
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf803c30033400320c0c800c100f0400fc000c000f003c04000d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 556185197
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0030403c10003400fc000c000f0033c00ffc
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3000f80f3e00f0c33f2000c8303203cc83ff2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 620185197
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc8303200334000d030340ccd003040cfc03ff00cf0000c000f0003f003c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0c0303cf8000303c0c3ff2000f83f320f0c80f320cfc80c3e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 812185197
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0400d0f073c13f070fc03070f000c00f003f30c1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf03e0fcf3f300c8c32c334ccdf33403e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1260185197
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000c83032000f803c10003400fc000c000f00030400cd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 111384817
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c133070f000c303003c00c1
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03200f80cd3f0400dc0370cd
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 175384817
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03200f80cd3f0400dc3343c103070c1000403003c30f0c0073c1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1519384817
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c1c3c0cf000c303003c00c1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f03200f80fe0f373cdc0340cdc334032
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 14319384817
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100370c10f073c1c3c0cf000c3c3003c00c1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03ec0f80fecf34032c334ccd0f37032
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 303384817
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c03203370cd00f8fc10f073c1030403003c30f0c30400d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 431384837
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f0003000d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 431384857
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c00d033403200040c100c00f000303c1
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 431384877
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f0003000d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 431384897
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c0cd00c803e03043c100c00f0003000d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 431384937
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f0003000d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 431384957
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c00d033403200040c100c00f000303c1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 431384977
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f0003000d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 431384997
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c0cd00c803e03043c100c00f0003000d
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 431385037
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c00d033403200f00c100c0c3003c03c1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 431385057
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10007001300403c00c00f0c3c303c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c33403200f800d0f073c13f040cd
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 431385077
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04cfcf3f00c130f3c3c00c00f000f00fc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300fc32033403230c803e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 431385097
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f000f000d
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 431385137
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f000f000d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 431385157
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cd00c803e03043c100c00f000f000d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 495384817
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03033403200f83c100c00f0030400d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 559384817
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03033403200f83c100c00f0030400d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1903384817
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03200f8c030f0400d00c00f003040cd
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 8303384817
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03200f8c030f0400d00c00f003040cd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 14703384817
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0cd00c803e03043c100c0c3003c000d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21103384817
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03200f8c030f0400d00c00f003040cd
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 751384817
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070f000c3c3003c00c1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f8ccd00340cdc334032
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 815384817
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f0040c1c30400100c00f0c3c3001
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80cd3f07fc100370cd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 879384837
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700c00c00f0c3c0ccc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc3200fb0cd3f0400d0334032
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 879384857
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc3200fb0cd003700d0334032
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 879384877
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f803200340cdc337c32
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 879384937
noncomputable def c331tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x216c5a6a00085b0d9a800207c5a6a000837169a80008001e6a00081f0d9a8000000006020aa8007c24abea001f090008370d9a8
noncomputable def c331tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afab716c3c82aa7c5b0f2afa9f16c3c82aadc5b0f20aadb0dc3cabea7c370f20aab70dc3cabeadc370f2afadb0dc3c
noncomputable def c331tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244824063036) c331tlll c331tllr
noncomputable def c331tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d5f8b62d51f57e1b8b5404158b62d51557e2d8b547d5e03e2d5010561b8b54abeb6c5b0f010500f8b54555e03e2d51557e1b8b54
noncomputable def c331tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x81f1654d00207c35534008370d54d00216c3553400062d38410008000143400000f3811000186ce104008000754d
noncomputable def c331tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c331tlrl c331tlrr
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244887014460) c331tll c331tlr
noncomputable def c331trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d5e03e2ad9f578000a9e041403e2ad955780f8ab601140000e081050000a9e00216c5953555480003827d520000e095578000a9e
noncomputable def c331trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10561b86da041403e1b6955780f86da7d5e03e1b69557e2d8ab6555f86e2ad9f57e1b8ab604158b62ad9f57e2d8ab6
noncomputable def c331trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70164122294) c331trll c331trlr
noncomputable def c331trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabea7c35f8e0aa80077e3abea001df8e0aa9f0d7e37d5f8b61b6a0aa80004837d5f86e1b6810562d86da555f8b61b6aafa8000483
noncomputable def c331trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afadb167e382aadc59f8eafab7167e382ab6c59f8e0aa9f167e3abeadc35f8e0aadb0d7e3abeb6c35f8eafa9f167e3
noncomputable def c331trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244849227747) c331trrl c331trrr
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466699581146) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2205246797) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18b630dc00f8b62cdc58f8b5b0d6e1a7c340038000), (unpackWindows 8 3 5 0xabeb05540083eaf555e08280020000), c331t⟩
theorem c331tlll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlll.values = true := by
  decide +kernel
theorem c331tllr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tllr.values = true := by
  decide +kernel
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244824063036) c331tlll c331tllr (by decide +kernel) c331tlll_closed c331tllr_closed
theorem c331tlrl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlrl.values = true := by
  decide +kernel
theorem c331tlrr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlrr.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c331tlrl c331tlrr (by decide +kernel) c331tlrl_closed c331tlrr_closed
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244887014460) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trll.values = true := by
  decide +kernel
theorem c331trlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trlr.values = true := by
  decide +kernel
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70164122294) c331trll c331trlr (by decide +kernel) c331trll_closed c331trlr_closed
theorem c331trrl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trrl.values = true := by
  decide +kernel
theorem c331trrr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trrr.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244849227747) c331trrl c331trrr (by decide +kernel) c331trrl_closed c331trrr_closed
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466699581146) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2205246797) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 879384977
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f0400d0337ccc00c00f033300c1
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e00fbc3e0cfbf3e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 879385037
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07cfc03070c1c3c3c3c00c3c3003c0cfc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cc032f0c803ec334ccdff0400d0337ccd
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 879385077
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300f8032f0cbc3e00340c10f04cfc00c00f0f3f00cd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 943384817
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03200f8c330f0400d00c00f003040cd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 1071384837
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc00d033403203300c100c00f000303c1
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 1071384857
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03043c100c00f0033000d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 1071384877
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03043c100c00f0033000d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 1071384957
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc00d03340320c040c100c00f003303c1
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 1071384977
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd0333400c100f04000d0033003cc000c000f0033c00fcc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f300cf80f3e00cc80f32000f83033
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1071384997
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd0333400c100f04000d0033003cc000c000f0033c00fcc
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30c0cc0333000f8033e03cf80f33
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1071385037
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070fc03070c1c3c0c3c00c3c3003c00fc
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c803ec0fb0cd3f0400d0334ccd
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1071385077
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f80cd00c8c3e0f07cfc03040fc00c00f033f000d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1071385157
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03043c100c00f003f000d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1135384817
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33033403200f83c100c00f0030400d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 2479384817
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c3c00c100c303003c30c1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc032c0340cdc33403e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15279384817
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x343c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03ec334ccd00cb03e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 17903384817
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc3ef0fbc3300c800d03340c100c00f00f0403e
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 127384897
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0cd00c803e03043c100c00f0003000d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 127385097
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c300f8c03030f0cd003700d0334032
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1599384817
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03200f80c30f0400d00c00f003040cd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14399384817
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0cd00c803e03043c100c0c3003c000d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 767384897
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c0c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03200340cdc33403e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 767385097
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03043c10034c3c00c3c3003c3c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cf03ef33403200fbc33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2239384817
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070f000c303003c00c1
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80f3c3cf0cd003700d0334032
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 15039384817
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400d03340c100c3c3003c03c1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330fc0f300c803ec0f8cf3
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 9027065077
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c32030c0c100c003c0c0400d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 10307065077
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320003400320c0c80f3c000c0003c00cf000c1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c00c30c3c833f20ffc80cc3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 79865137
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0cd00c800e03043c100c00f000f000d
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 111865137
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c300f8c03030f0cd003700d0334032
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 14390264817
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0cd00c803e03043c100c0c3003c000d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 20742264817
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03200380c30f0400d00c00f003040cd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 20774264817
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0cd00c803e03043c100c0c3003c000d
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 20783864817
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f073c13f040c100c00f0c3c30c1
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300c0c3c30c003c33403200fb003
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 387064817
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c33203c83f2003430d00c03300304032
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 451064817
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc80c303040300c0400d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 732664897
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c10037c0c00c0c3030300c1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03300cb03200380f3
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 758264897
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c0c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03200340cdc33403e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 758265097
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd03340c1ffc0c3c0f07cf00fc00f000c3c3033c0ff0
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cc3fe03fb0fecff803200f8fcdf3343cdff3703e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 8387065197
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ffc0304f3c00c033030f0cfc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3f200c833203c80f3
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 9667065197
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03203cc0c100c0c3c0c0400d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8527864817
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0370c1330400dccc0f3000c0c300cc00c1
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8f3203c8cf200c8c32cc340cdc334332
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc3333c38cce0038c0e0c38fce
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00fc3cc3f3cfcf30f
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 21327864817
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd03370cd3f043c1cf0400d03073f03fc30f000c00f00fc30c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fc3ff00fc0f3c3cc0ff00cc0ce0f3800e00c8c32303b033
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 8579065077
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc830d00c8c320cf00c100c033000f000d
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf0f033cccf03cc3f333c83f23fc8c0f
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 15030264817
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03043c10034cf000c3c3003c03f0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3fe03cf03e0f3403200f80fe
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 21379064937
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc800d0c343cc00c033003300c1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f303c83f203ccc3f
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21379064957
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03203cc0c100c00cc0c0400d
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1030264897
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3003380033000c800cd00f34000e03f0400c100f0403f0000c000f000030000d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 2319864817
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00320033800f303f04000d000c003f00030403cd
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15119864817
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0033003cc000e00f34003200338000d00f040fc100fc000300c0c000f00030400cd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 16399864817
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10c00400c1c03040001c000703f0000c003f030fc0c001
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3000fc00cec033800f3c0f34c3cd0ff04000d00f340032
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 17679864817
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073f03fc0cf000c00f0c3c03f0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3400d0f073c13f040cd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3ce3f380ce30c800e3038cce
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f03cf0f300fc0ff
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1062264897
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f300f340032003f800c103f0403f0000c030f00c030000d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1065464977
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200f3435223279da9140025a2f40d000079b4804002000040d223200028740444d73b640000000c80400000f3690000000006000005a2f180011003ced9000045e3201
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x88c9e6b9d32232b9ae74c00200079a3466935cd7680004ed17932232001e74c0444ed1cbe0110001f3380021e768a201100000e0919a00003820008b9da28919a00f35da
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 587519715909) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173b1e769ae603ce768da2f5cd679ac0038000), (unpackWindows 4 3 5 0x223202200020000), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 587519715909) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1065464997
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301c004c01cf330cc0f300013fc03f0cfc30f000c00f033c00cc
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340cd0c3700d303730d3f043c1cf070c13c040c1330400d
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e0fc80f2c3cb3f20cc8032c0cb3cd33343cd3f37332
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f3cccf3fe0ccf0feccf80fe0ff8f33
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1065465177
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000040d000998bd03400045e32015eae00008040000003201000079b48048420000201b908000080400000f369000000000600000662f180011003cf3d35720000201
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200079a3223a001e74d1da00f35e601113cc7af80440007ece00013cc5e4d1da0000382a2f40002e7bb458007d4d000803cd0d488e9e79a4501100000e080021e798a2
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588007868957) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf3c80f39e6398bc0038000), (unpackWindows 11 3 5 0x44768bd2f574769da2c0446ae4b90842100020000), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588007868957) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1065465197
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cff0001c004ff000c03f0cfc03fc
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d0334fc1c3043c1cf0400d
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f803ec0f80320f373cd3f37032
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f30ffb3fe03cccf3
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3628664817
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04ff000c03f0cfc3ff0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cdff0400dc0370cd
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3e30cbc3200fbc3e
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c0f3cff8ffefffb0f3
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 6188664817
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07ff003070c10fc33f000c00f0c3c0ff0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3cd3f37fcd03370cd3f07fc100343cd
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fef0c803e30fb0fe
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cc00ffff803303cf00f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 11308664817
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd0f340320f0400d00c03f0030430d
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 12588664817
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3203343cd00c83c100343f000c00f0030430d
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3fff80330ccfcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303fc0f0c3c0cf
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 22828664817
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04ff000c03f0cfc3ff0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff370cdff0400d03343cd
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3ef0c803e30f80fe
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff0f33ffbffe03cc0ff
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 24108664817
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e00c8c32f0c800d03340c100c03f00f043cd
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cc3f303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part099
