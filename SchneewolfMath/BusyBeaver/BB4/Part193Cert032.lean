import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3217M : Machine 4 := unpackMachine4 1342583457
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df0c40f1c3c4cfcf3f00fc00c3c3cc3f3031
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3fcbff2f3c83f2cfc8cfe
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 2622583457
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd00340f1c3c7c0dc0c7cfc00c7c3c00c0c3c33f3c31
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf33fbcfecf3f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 7742583457
noncomputable def c3219tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x666392bf558dc000070000389400007fbf4389400007015fa5c4cc799000008940000000000180000007fdfa18001e3900000894e4b9900000894
noncomputable def c3219tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1e28000002818e599000af8fc8e639000af8fc01e392bfef8fccc792015faaf0cb331015faaf03c731015faaf0cc731015faaf066599000af8fc
noncomputable def c3219tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504933038708956) c3219tlll c3219tllr
noncomputable def c3219tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6663c0000091500000fbf43281000f10000040d000f17fdfa40de4b92000002818f331000002819733100000281cc792000002810000000003281
noncomputable def c3219tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1e392bf55645665992bf556458e5992bf55645cc79200005e3d8f25c00000915cb33100005e3dcc73100005e3d3c731015ffe3d
noncomputable def c3219tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504945186113813) c3219tlrl c3219tlrr
noncomputable def c3219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063438197457537) c3219tll c3219tlr
noncomputable def c3219trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8e588000affe9cc72c015fa455cc731015fa45566588000affe9cb32c015fa4558e6392bf556456663c2bf55bc98e63c2bf55bc93c72c015fa455
noncomputable def c3219trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3c72c015ffca2000f100005ca2cb32c015ffca20000000065382000eb000affe901e282bfeffe98e63c000af97d000007e865382
noncomputable def c3219trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504859287486441) c3219trll c3219trlr
noncomputable def c3219trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8e63c00005ccacc799000057c6e4b99000057c66663c00005cca00007015ff7ae3c731015ffca2cc731015ffca2000f17fdffca201e39000057c6
noncomputable def c3219trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8f25c000afd676663c000afd678e63c000afd67000002bfefd1fcb3317eab7cf23c7317eab7cf2cc7317eab7cf2000f1000afd67
noncomputable def c3219trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2518276764622026) c3219trrl c3219trrr
noncomputable def c3219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3596691536084130) c3219trl c3219trr
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1801245596931653) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x15ff7fdfa015fa2bf552bfef000af00005fbf430000300000), (unpackWindows 20 4 5 0x8f25c8e63c6663ce4b99cc7998e6396663901e398e59966599cc792cc7313c731cb331000f1cc72c3c72ccb32c0000700000), c3219t⟩
theorem c3219tlll_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tlll.values = true := by
  decide +kernel
theorem c3219tllr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tllr.values = true := by
  decide +kernel
theorem c3219tll_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504933038708956) c3219tlll c3219tllr (by decide +kernel) c3219tlll_closed c3219tllr_closed
theorem c3219tlrl_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tlrl.values = true := by
  decide +kernel
theorem c3219tlrr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tlrr.values = true := by
  decide +kernel
theorem c3219tlr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504945186113813) c3219tlrl c3219tlrr (by decide +kernel) c3219tlrl_closed c3219tlrr_closed
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063438197457537) c3219tll c3219tlr (by decide +kernel) c3219tll_closed c3219tlr_closed
theorem c3219trll_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trll.values = true := by
  decide +kernel
theorem c3219trlr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trlr.values = true := by
  decide +kernel
theorem c3219trl_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504859287486441) c3219trll c3219trlr (by decide +kernel) c3219trll_closed c3219trlr_closed
theorem c3219trrl_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trrl.values = true := by
  decide +kernel
theorem c3219trrr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trrr.values = true := by
  decide +kernel
theorem c3219trr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2518276764622026) c3219trrl c3219trrr (by decide +kernel) c3219trrl_closed c3219trrr_closed
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3596691536084130) c3219trl c3219trr (by decide +kernel) c3219trl_closed c3219trr_closed
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 3) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1801245596931653) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 9022583457
noncomputable def c3220tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3fcccff0f3fccf3f330fc0f3f033fcffcf03f3ccfcf3303c000c0303cfc0f030fc
noncomputable def c3220tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc400f1f3cc40f31c3cc4ff313c0c70031f00c7fffccfff0fffc000c7f031
noncomputable def c3220tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3220tlll c3220tllr
noncomputable def c3220tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x37000d3ffc4cff1f3fc7fff103fc4f3f1fcfc4c3f100fc703f1f0fc70ff1
noncomputable def c3220tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3340ccdf033400cdc0334f0cd3fc343f0dcfc370f0d3c0340f0df3c37ff0d
noncomputable def c3220tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c3220tlrl c3220tlrr
noncomputable def c3220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3220tll c3220tlr
noncomputable def c3220trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff3400f2f3f340fcdc3f34ffcd3cf3703cdf0f37fccdf3334fccd00f37f3cd
noncomputable def c3220trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fcbcff2f0fc803f2c0fc80ff23f3cb0cf2f33cbf0f2f03c8f0f2033cbfcf2
noncomputable def c3220trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c3220trll c3220trlr
noncomputable def c3220trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfff8fffeff3fb3cfe3f3f83ffefc3fb30fe3c3fbfff2cffc8fff20c3f83cfe
noncomputable def c3220trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3f0fcff3f3f3fcffcf3f33cf3cf3fc3cf00f3f03cf0cf3c0fcf
noncomputable def c3220trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c3220trrl c3220trrr
noncomputable def c3220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c3220trl c3220trr
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fcc00), c3220t⟩
theorem c3220tlll_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tlll.values = true := by
  decide +kernel
theorem c3220tllr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tllr.values = true := by
  decide +kernel
theorem c3220tll_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3220tlll c3220tllr (by decide +kernel) c3220tlll_closed c3220tllr_closed
theorem c3220tlrl_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tlrl.values = true := by
  decide +kernel
theorem c3220tlrr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tlrr.values = true := by
  decide +kernel
theorem c3220tlr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c3220tlrl c3220tlrr (by decide +kernel) c3220tlrl_closed c3220tlrr_closed
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3220tll c3220tlr (by decide +kernel) c3220tll_closed c3220tlr_closed
theorem c3220trll_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trll.values = true := by
  decide +kernel
theorem c3220trlr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trlr.values = true := by
  decide +kernel
theorem c3220trl_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c3220trll c3220trlr (by decide +kernel) c3220trll_closed c3220trlr_closed
theorem c3220trrl_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trrl.values = true := by
  decide +kernel
theorem c3220trrr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trrr.values = true := by
  decide +kernel
theorem c3220trr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c3220trrl c3220trrr (by decide +kernel) c3220trrl_closed c3220trrr_closed
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c3220trl c3220trr (by decide +kernel) c3220trl_closed c3220trr_closed
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 10302583457
noncomputable def c3221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5a0000a06d168000281000eba2f34248880ab6ec3b500000a040038003694922202af341168800069400000000600ed880006946da20001a522d880abcd0
noncomputable def c3221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x49055e651512415799456c900016cb51168005b2d049055d2cb62db0000715000145e6474076800040d6d9c0000a040000003281922c0001c551240005b2d
noncomputable def c3221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195879957121) c3221tll c3221tlr
noncomputable def c3221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6da200156d800395745b601da0016288ed880055b645a200156d80092e8b46500000194e0a48900ab465445a55e651648b00abdd18b6402ad1940005174382
noncomputable def c3221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x922c02ae91e2db00aba476c9055ee3680002e8ba1f01da02ae91d11695748da049055ee36912415748da8b6c00162e812415748da6c9055d2369124157b8da
noncomputable def c3221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2511213713594) c3221trl c3221trr
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865112066373) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaba2e8b015600140018000), (unpackWindows 16 3 5 0x8b6d245a2d949120024db451689db1922288b4076b648449009200038000), c3221t⟩
theorem c3221tll_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tll.values = true := by
  decide +kernel
theorem c3221tlr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tlr.values = true := by
  decide +kernel
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195879957121) c3221tll c3221tlr (by decide +kernel) c3221tll_closed c3221tlr_closed
theorem c3221trl_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221trl.values = true := by
  decide +kernel
theorem c3221trr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221trr.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2511213713594) c3221trl c3221trr (by decide +kernel) c3221trl_closed c3221trr_closed
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865112066373) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 14142583457
noncomputable def c3222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3c83f2f3fbc0df0c40f1f3f0030f0f0cfcc0c4cf2
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3222t⟩
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  decide +kernel
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 15422583457
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc0340f1c3c7c0dc0c7cfc00c7c3c00c0c3c33f3c31
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33fbcfecfff3f23fcbcf2c3c8cf20fcbff2
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 16702583457
noncomputable def c3224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcf20fcbcfef037c3103c4cfc00c3c3cc0c4cf2
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3224t⟩
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  decide +kernel
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 20542583457
noncomputable def c3225tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d7c015b99e8bbd1c015b99e8d411c015b99e8e6a172b7337d47ddf72b7337d485df72b7337d43bd1c015b99e800007015b95bc000070000379400007ab72379447357000007940000000000180000009d5b918001df7000007945f3570000079401df72b7337d4
noncomputable def c3225tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3beef015b944d01d7c00005d353bd1c6e675d35bbd1c00005d358239a000008153af9a00000815d411c00005d35000ef9d5b940d00000ab723281000ef0000040d5f350000002813beef00000281e6aef00000281473500000028100000000032817a39a00000815
noncomputable def c3225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32882269618817) c3225tll c3225tlr
noncomputable def c3225trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xef00005ba20000000065382000006e465382e6a082b733af17dde82b733af185de82b733af1000eb2b733af101de8cceade65e6a08000ade65000eb000ade657dde8000ade65d42ef015b944d47350015b944d7a39a2b73385585de8000ade6501de82b733af1
noncomputable def c3225trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3af9a000adcdf7a39a000adcdf8239a000adcdf00000cceadc9f8239a00005bc23af9a00005bc2000ef000adcdf5f357000056be01df7000056be47357000056be473506e675ba23beef6e675ba2bbeef6e675ba2d42ef6e675ba2000076e6756ae7a39a00005bc2
noncomputable def c3225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1028349451170) c3225trl c3225trr
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3306158473057357) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x9d5b9015b96e6752b733ccead000ad00005ab7230000300000), (unpackWindows 25 4 5 0x1d7cd411cbbd1c3bd1c3af9a8239a7a39a5f35747357e6a1785df77ddf701df747350d42efbbeef3beef000ef000ebe6a0885de87dde801de80000700000), c3225t⟩
theorem c3225tll_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225tll.values = true := by
  decide +kernel
theorem c3225tlr_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225tlr.values = true := by
  decide +kernel
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32882269618817) c3225tll c3225tlr (by decide +kernel) c3225tll_closed c3225tlr_closed
theorem c3225trl_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225trl.values = true := by
  decide +kernel
theorem c3225trr_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225trr.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1028349451170) c3225trl c3225trr (by decide +kernel) c3225trl_closed c3225trr_closed
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 3) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3306158473057357) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 21822583457
noncomputable def c3226tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd6200000a0400000032813bd00000a05f578000281c55e0000a04eaa95b77ccaaaa56ddf3358a800079400000000600efa8000794000e000de52afa95b77cc
noncomputable def c3226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2afa95b753d01d402b7574eaa95b753daaaa56dd4f4efa95b753daab400170d6afd0005c3556b00002055fac00008153ab400170d400395b753d
noncomputable def c3226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038029) c3226tll c3226tlr
noncomputable def c3226trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2afa80056bed62a0015af8000006538201de0016a88efa80056be3ab456de786aad15b79e17d5402b757555780add5d7d5e02b7576afd15b79e1
noncomputable def c3226trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15ac00adbd77eb002b6f5c07780adbd7555e02b6f5df5780adbd77d54dbceba9557b6f3aea7eb00016b0807536f3aea5554dbceba9f57b6f3aea
noncomputable def c3226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489279933122) c3226trl c3226trr
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926737245) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15b7015a00140018000), (unpackWindows 18 3 5 0x2afd555a3ab4fd615ac6b15abea77d6aaa9d557d5eaabc077beaa555403a80038000), c3226t⟩
theorem c3226tll_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tll.values = true := by
  decide +kernel
theorem c3226tlr_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tlr.values = true := by
  decide +kernel
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038029) c3226tll c3226tlr (by decide +kernel) c3226tll_closed c3226tlr_closed
theorem c3226trl_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226trl.values = true := by
  decide +kernel
theorem c3226trr_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226trr.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489279933122) c3226trl c3226trr (by decide +kernel) c3226trl_closed c3226trr_closed
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 2) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926737245) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 23102583457
noncomputable def c3227tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b500000a0637880abbcca62202aef30003ae6bbccc5220001a50003800369400000000600ed88000694bd220001a50f7880abbcc
noncomputable def c3227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd3000168b698a0000715bc6e00168b711b8005a2d0000000ca04076800040da45a0000a06f470000281c51c0000a0637a0000715
noncomputable def c3227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861465670273) c3227tll c3227tlr
noncomputable def c3227trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de800162eb14880055b6000e55cd6d8f7a00058ba01da0016288ed880055b63de802af1340000065382000135cce0af4880055b6
noncomputable def c3227trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a00ab9c701da02ae71cf7a00ab9c78de802ae71ef4c15738d201ee55ce34af1b95738d2c46e55ce3480002e6b99f
noncomputable def c3227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854542661818) c3227trl c3227trr
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33174272557) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xab9ae6b015600140018000), (unpackWindows 16 3 5 0xbd3188def1b80f7a6291bd0f7a53118de27bc7148de913b6203b40038000), c3227t⟩
theorem c3227tll_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tll.values = true := by
  decide +kernel
theorem c3227tlr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tlr.values = true := by
  decide +kernel
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861465670273) c3227tll c3227tlr (by decide +kernel) c3227tll_closed c3227tlr_closed
theorem c3227trl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227trl.values = true := by
  decide +kernel
theorem c3227trr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227trr.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854542661818) c3227trl c3227trr (by decide +kernel) c3227trl_closed c3227trr_closed
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33174272557) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 78591457
noncomputable def c3228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2003b3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3228t⟩
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  decide +kernel
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 206591457
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2003b3f200cb0320fc8ff2
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 270591457
noncomputable def c3230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2003b3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3230t⟩
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  decide +kernel
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 398591457
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400f1c03c7c0f10c3f330fc000c30030cc0c3f0fc
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfcbf3f2c003b03f2f0337c03200fcbc3f2
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 2) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 526591457
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2003b3f200cb0320fc8ff2
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 718591457
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2003b3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 846591457
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff2003b00e0fcb3f2f33703230c8ff2
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 910591457
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c7c0d0337cfc00c0c3033f00f1
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cfff20fcb3f23fc800e
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 1102591457
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2003b3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 94591457
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000cff2c0c83f2cfcbff2
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 222591457
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c7c0d0337cfc00c0c3033f00f1
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000cff2c0c83f2cfcbff2
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 286591457
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000cff2c0c83f2cfcbff2
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 414591457
noncomputable def c3240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c0fc30cccc00c30000c330303c0c33c30
noncomputable def c3240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334fc0df033400f10c3f030310f0c4f00d
noncomputable def c3240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c3240tll c3240tlr
noncomputable def c3240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc303b000e3003bc332f0f37c032f30c803f2
noncomputable def c3240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c0fcc0300c0fc003c0c3800cec03383003
noncomputable def c3240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c3240trl c3240trr
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3f00), c3240t⟩
theorem c3240tll_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tll.values = true := by
  decide +kernel
theorem c3240tlr_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tlr.values = true := by
  decide +kernel
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c3240tll c3240tlr (by decide +kernel) c3240tll_closed c3240tlr_closed
theorem c3240trl_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240trl.values = true := by
  decide +kernel
theorem c3240trr_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240trr.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c3240trl c3240trr (by decide +kernel) c3240trl_closed c3240trr_closed
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 734591457
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00ccff2c0c83f2cfcbff2
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 862591457
noncomputable def c3242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0340cdc337cfc03c7c3000c0c3033f30f1
noncomputable def c3242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c038033c0ccff2ffc83f230cbc32cfc800e
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3242t⟩
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  decide +kernel
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 926591457
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c7c0d0337cfc00c0c3033f00f1
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cfff20fcb3f23fc800e
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 238591457
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fff200fb3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 302591457
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c7c0d0337cfc00c0c3033f00f1
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fff20fcb3f23fc803e
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 494591457
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc3c400dc037cfc00c0c3033f00f1
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff200f83f2c334032c0cb3f2
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 558591457
noncomputable def c3247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff2c0c83f2cfcbff2
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3247t⟩
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tl.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tr.values = true := by
  decide +kernel
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 750591457
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ffc803ec0fb3f2f3370320fc8ff2
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 878591457
noncomputable def c3249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff200fb03e0fcb3f2f337032f0c8ff2
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3249t⟩
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tl.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tr.values = true := by
  decide +kernel
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 942591457
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03e30ccff2c0c83f2cfcbff2
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 1070591457
noncomputable def c3251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3f00f1c3c70fc00c0c3003f0cfc
noncomputable def c3251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff200f83f203370cdc0cb3f2
noncomputable def c3251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3251tl c3251tr
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3251t⟩
theorem c3251tl_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tl.values = true := by
  decide +kernel
theorem c3251tr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tr.values = true := by
  decide +kernel
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3251tl c3251tr (by decide +kernel) c3251tl_closed c3251tr_closed
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 1134591457
noncomputable def c3252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff200fb3f2c0c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3252t⟩
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  decide +kernel
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 126591457
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd30340f1c3c7c0df3f30fc33f003c00c0c3003f0c31
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3030f0c3cf0c03e03f8ff20fcb3f2ffcb0fe
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 190591457
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400df037cfc00c0c3033f00f1
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3ffc803e030f3f200cb0320fc8ff2
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 254591457
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030cff2c0c83f2cfcbff2
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 830591457
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037cfc00c0c3033f00f1
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccff2c0c83f2cfcbff2
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 1086591457
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd003c4f00df033430fc000c330303cfc00ffc
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ffbc0f30cfccc0fef00c803f2c00f8c3fe
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 1214591457
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccff2c0c83f2cfcbff2
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 65799457
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c00c3f2cfc8ff203c70f100c0cfcf3f3c0d
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 132999457
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c403130c7c3130f0cfc00c003cc0f3cfc
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec00c0cec338ccecfc8ff203cb0f20fcbff2
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 136199457
noncomputable def c3261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1c3c700df3f003100c0c3c33f3c31
noncomputable def c3261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003333bcce000cff2c3c83f2cfcbff2
noncomputable def c3261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3261tl c3261tr
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3261t⟩
theorem c3261tl_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tl.values = true := by
  decide +kernel
theorem c3261tr_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261tr.values = true := by
  decide +kernel
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3261tl c3261tr (by decide +kernel) c3261tl_closed c3261tr_closed
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 152199457
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d3c37c0dc3c400d0c34031f0c4cfc00c0c3cf3f00f1
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3f338003c00cff2ffc83f203cb0f2cfc8cce
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 164999457
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c7c3103c4cfc00c0c3cf0f3cfc
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003ffc8cfef3fb3f203cb0f20fc8ff2
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 168199457
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df0c40f1c3c7cfc00c0c3c33f0031
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3f8ff2c3c83f2cfcbff2
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 1473799457
noncomputable def c3265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fff2c00f3f200c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3265t⟩
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  decide +kernel
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 4033799457
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fff2c00f3f200c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 5313799457
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003c00cff200c83f2cfcbff2
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 7873799457
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400f1c03c7c0f10c3f330fc000c300300c0c3f0fc
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3f2fcfcbc00300fcb03f20033700cdc00cbc3f2
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 10433799457
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff2c00f3f200cb0320fc8ff2
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 11713799457
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003c00cff200c83f2cfcbff2
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 14273799457
noncomputable def c3271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff2c00f3f200c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3271t⟩
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  decide +kernel
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 16833799457
noncomputable def c3272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c00c03f0fcb3f2f33403230c8ff2
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3272t⟩
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 18113799457
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c7c0d0337cfc00c0c3033f00f1
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cff2c0c83f2cfcbff2
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 20673799457
noncomputable def c3274tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2d6ee6a0078801b9a88d62006e6a000381b3894000000006014838000180000e000e250003b5b3894
noncomputable def c3274tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a900036760003b76d9b83c6addb66e0003836d9b801e3b6ee6a2358edbb9a8000ed6b66e0f1a836d9b8
noncomputable def c3274tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428994566568) c3274tlll c3274tllr
noncomputable def c3274tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a90000ec7400035b328101e20001434f1ab5b38e40001b6b6760078edad9d83c6a06ce3900000003281
noncomputable def c3274tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e20035534003b7737453c6addcdd1400383737450001b6cec74f1501b3ca1000ed6cdd14f1a8373745
noncomputable def c3274tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56310557) c3274tlrl c3274tlrr
noncomputable def c3274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56285656) c3274tll c3274tlr
noncomputable def c3274trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd994e0a2a4000038200000194e0a358edad54d01e2d6b5536358b5ad54d01e3b6b5534078edb3b55
noncomputable def c3274trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac55b6b76deb1535addb73c55b6b76deb150000db73c54000100d48b000068f3c5400036dcf1535addb7
noncomputable def c3274trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32403593898) c3274trll c3274trlr
noncomputable def c3274trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c0db5b3c0776dad6cf002db6b5b3c07735ad6cfac540db76dcf15376ddb7ac54ddb76dc00b35ad6cf
noncomputable def c3274trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d5db6edb3e35735bb6cf01ddb6edb3e357001b6cf002cddb5b3cf1b376d6cf01dc006db3c07735bb6cf
noncomputable def c3274trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038043502287) c3274trrl c3274trrr
noncomputable def c3274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036432891319) c3274trl c3274trr
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428938278221) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdb76d6ec00db5b30366ddb41b6edad6b5a00340018000), (unpackWindows 7 3 5 0x78d635880f13c5515200038000), c3274t⟩
theorem c3274tlll_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tlll.values = true := by
  decide +kernel
theorem c3274tllr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tllr.values = true := by
  decide +kernel
theorem c3274tll_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428994566568) c3274tlll c3274tllr (by decide +kernel) c3274tlll_closed c3274tllr_closed
theorem c3274tlrl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tlrl.values = true := by
  decide +kernel
theorem c3274tlrr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tlrr.values = true := by
  decide +kernel
theorem c3274tlr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56310557) c3274tlrl c3274tlrr (by decide +kernel) c3274tlrl_closed c3274tlrr_closed
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56285656) c3274tll c3274tlr (by decide +kernel) c3274tll_closed c3274tlr_closed
theorem c3274trll_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trll.values = true := by
  decide +kernel
theorem c3274trlr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trlr.values = true := by
  decide +kernel
theorem c3274trl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32403593898) c3274trll c3274trlr (by decide +kernel) c3274trll_closed c3274trlr_closed
theorem c3274trrl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trrl.values = true := by
  decide +kernel
theorem c3274trrr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trrr.values = true := by
  decide +kernel
theorem c3274trr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038043502287) c3274trrl c3274trrr (by decide +kernel) c3274trrl_closed c3274trrr_closed
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036432891319) c3274trl c3274trr (by decide +kernel) c3274trl_closed c3274trr_closed
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428938278221) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 21953799457
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff2c00f3f200c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 257799457
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003cfc8ff2ffcb0f1f037cfc00c0cfc03c43f2
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 1665799457
noncomputable def c3277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1f034cfc00c0c30f0c3cfc
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffcb003003f3f23337ccd0fc8ff2
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3277t⟩
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 4225799457
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffcb003003f3f2f3340320fc8ff2
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 8065799457
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c3f23337ccdc00c0f1f037c3000c0c3033f00cd
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 10625799457
noncomputable def c3280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f003003fc3200c8c320fc8ccdf0340cd33f003030c3c3003c7ccd
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3280t⟩
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  decide +kernel
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 14465799457
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1f034cfc00c0c30f0c3cfc
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffcb00300ff3f23337ccd0fc8ff2
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 17025799457
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffcb00300ff3f2f334c320fc8ff2
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 20865799457
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7c0d3ff3ff033f00f10fc0cf0f3c3c3000c0c3003c0ff0
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fffcd0fc83cd3337ccd3f37003
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 452999457
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4cfc00c003cc0f3cfc
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c338ccef33bff20fcb3f23fc80ce
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
