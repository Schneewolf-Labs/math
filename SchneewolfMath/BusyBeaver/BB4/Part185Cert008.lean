import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1051M : Machine 4 := unpackMachine4 17024239437
noncomputable def c1051tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c303f0c3f030000c330303c0c00c30
noncomputable def c1051tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c0ff30ffcc03f30cccc0f330fccc33f30
noncomputable def c1051tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c1051tllll c1051tlllr
noncomputable def c1051tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc0f3f0fcfc3fcf0fc3c33cf03f3c333f0
noncomputable def c1051tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0f03cfc0f0303cfffc0c03cf00f3303c
noncomputable def c1051tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1051tllrl c1051tllrr
noncomputable def c1051tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c1051tlll c1051tllr
noncomputable def c1051tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c33cf0cf0fc3cf30f03c3ccf0f3fc3c
noncomputable def c1051tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf33f3c3fcf3cf3c3ccf3f33c33cf03f3c
noncomputable def c1051tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1051tlrll c1051tlrlr
noncomputable def c1051tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff333fc3cff0c3fc3f3f3fcfcf0ff3ccfc033f0ccfc3c3f0c0fcf03f330fcfc3f33cfc
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1051tlrl c1051tlrr
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c1051tll c1051tlr
noncomputable def c1051trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf0337fffcf3ff33ffc3fff000f1
noncomputable def c1051trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3343ccdcf334cccd3c337f0cd03337cccd
noncomputable def c1051trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1051trlll c1051trllr
noncomputable def c1051trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f37f3cd33f3733cd30f37c3cd0cf34f3cd
noncomputable def c1051trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf308f0c2fc30830c2cff34ffcdfff3730c2
noncomputable def c1051trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1051trlrl c1051trlrr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1051trll c1051trlr
noncomputable def c1051trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff08f3c2fcf0833c23f30bfcc200f0b33c2
noncomputable def c1051trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cf303fcc0c33033ff0bffc200c0f3303
noncomputable def c1051trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c1051trrll c1051trrlr
noncomputable def c1051trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcff3f3f3fcffcf3f03cfccf3f0fcfcf33f0ccff333f30cfcff03ffc0c033ff0cfff33f
noncomputable def c1051trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1051trrl c1051trrr
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1051t⟩
theorem c1051tllll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tllll.values = true := by
  decide +kernel
theorem c1051tlllr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlllr.values = true := by
  decide +kernel
theorem c1051tlll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c1051tllll c1051tlllr (by decide +kernel) c1051tllll_closed c1051tlllr_closed
theorem c1051tllrl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tllrl.values = true := by
  decide +kernel
theorem c1051tllrr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tllrr.values = true := by
  decide +kernel
theorem c1051tllr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1051tllrl c1051tllrr (by decide +kernel) c1051tllrl_closed c1051tllrr_closed
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c1051tlll c1051tllr (by decide +kernel) c1051tlll_closed c1051tllr_closed
theorem c1051tlrll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlrll.values = true := by
  decide +kernel
theorem c1051tlrlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlrlr.values = true := by
  decide +kernel
theorem c1051tlrl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1051tlrll c1051tlrlr (by decide +kernel) c1051tlrll_closed c1051tlrlr_closed
theorem c1051tlrr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlrr.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1051tlrl c1051tlrr (by decide +kernel) c1051tlrl_closed c1051tlrr_closed
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trlll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trlll.values = true := by
  decide +kernel
theorem c1051trllr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trllr.values = true := by
  decide +kernel
theorem c1051trll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1051trlll c1051trllr (by decide +kernel) c1051trlll_closed c1051trllr_closed
theorem c1051trlrl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trlrl.values = true := by
  decide +kernel
theorem c1051trlrr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trlrr.values = true := by
  decide +kernel
theorem c1051trlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1051trlrl c1051trlrr (by decide +kernel) c1051trlrl_closed c1051trlrr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1051trll c1051trlr (by decide +kernel) c1051trll_closed c1051trlr_closed
theorem c1051trrll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trrll.values = true := by
  decide +kernel
theorem c1051trrlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trrlr.values = true := by
  decide +kernel
theorem c1051trrl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c1051trrll c1051trrlr (by decide +kernel) c1051trrll_closed c1051trrlr_closed
theorem c1051trrr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trrr.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1051trrl c1051trrr (by decide +kernel) c1051trrl_closed c1051trrr_closed
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 17088239437
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5552281019ea95ab200000003281019eaaaab200034ad2794019e01aab20067daaaac8000c3549e50cd8000048c000c000de51b04800018000000000600cf48000180019e00012300035552794
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x66806a9430000a95a46c003006a6bf0000aaaa46c0005a45302019a000e0a80005aaa91b00000194c08003555553d000d2b554f40030d52b35019e000d494cd80003525000c35554f40002a45302
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78455425) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x54ad2b56aaa8d5595a555486a95aaa555401a80018000), (unpackWindows 5 3 5 0x19b0019e03340030000), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78455425) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 17344239437
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ffc03c70f10ff33fcc3f0cfcf3f0ffc
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cc2f3083c2cf34fcd3337ccd0f37fcd
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33ff08333cccff33
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 17472239437
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd03c70f1c334c3c03f3c3000c0c30c0f30fc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ccff33ccfffc20ccf3c2f3083c23f0b333
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 17664239437
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd333f000f1303f3333c003f00cfccc0f0c03c0c0f0f030000c330303c3c0333c
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfc3333cccccc33f0cf0b30c200f0b33cdcc33433cd0c30b33c2
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 17728239437
noncomputable def c1056tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0fcfc33ff0ccfc0fcf0ff3c0f3f0fc3c330f03c3c0f030000c33030fc0c33cf0
noncomputable def c1056tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf3cf3c3ccf0333ccccf3f33c30cf0f03cfc0f0303c300f3c03ccc0f3c33c
noncomputable def c1056tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1056tlll c1056tllr
noncomputable def c1056tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcfccf3f0fcfc333f3f0fc033f3ccfccc3f0c0fcf03f3ff3ccfcf0ff3c003f0f0fc
noncomputable def c1056tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033430cd033c7fffc003c4c0cdcfff0cffcf3ff0f3fcf0ff333fcfcff0fffc
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1056tlrl c1056tlrr
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1056tll c1056tlr
noncomputable def c1056trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdccf34f3cdf0f37fccd30f3433cdcf337cccd0f3340ccd3c337f0cd33334fccd
noncomputable def c1056trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff30803c2cf30bf0c20f308fcc2cc30bffcd0c30b3fcdf3f343fcd3ff34f0c2
noncomputable def c1056trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1056trll c1056trlr
noncomputable def c1056trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff330fccf3f333cccc3333ccccff333fff0b3fc23ff0bf3c2ccf08f3c20ff080333
noncomputable def c1056trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f0fcfccf3ff3cff3f3ffccff333f3ccffc33f00cfcc33f0ccfc0f3f
noncomputable def c1056trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1056trrl c1056trrr
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1056t⟩
theorem c1056tlll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlll.values = true := by
  decide +kernel
theorem c1056tllr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllr.values = true := by
  decide +kernel
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1056tlll c1056tllr (by decide +kernel) c1056tlll_closed c1056tllr_closed
theorem c1056tlrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrl.values = true := by
  decide +kernel
theorem c1056tlrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrr.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1056tlrl c1056tlrr (by decide +kernel) c1056tlrl_closed c1056tlrr_closed
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trll.values = true := by
  decide +kernel
theorem c1056trlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlr.values = true := by
  decide +kernel
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1056trll c1056trlr (by decide +kernel) c1056trll_closed c1056trlr_closed
theorem c1056trrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrl.values = true := by
  decide +kernel
theorem c1056trrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrr.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1056trrl c1056trrr (by decide +kernel) c1056trrl_closed c1056trrr_closed
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 18304239437
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0cfcf3f3f3c0cf0f3c03f0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0c3c23f37fcdf337ffc03c4ccd0f34303
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 18368239437
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00c40f100343fc3ff0cfcfcf00fcf3f3ffc
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c3c2ff340c2000fccd0f340cd3c37f0d3334fcd
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcfc3ff0ccc33c0ff03f30c03f
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 18944239437
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3cc33f3cfc3c203c4ccdf334cf3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 19008239437
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3fffcfcf33fcc33f0ccffcd0f083cd3337ccd3f34cf3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 20480239437
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff343c20cfcccdf3340f13ff3ffc0fc4fcd
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 21760239437
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c3ffc0303c0ccf0fcf0000c0f0303c3c0f3f0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ff3403c200cfc30cd033f000f1033c433cd
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 23232239437
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0300cfc0cc20c33403cd00f08033c003f030f0000c0f0300c0f000f1
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 23296239437
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00f0c033f00f0803cd033080f03003c4033c003f030f0000c0f0300c0f030cd
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 23424239437
noncomputable def c1065tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0ff300c3c0fc30000c0f030030c0f330
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0303c0f0f03ff03f3c033f03cfc0fff0
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1065tll c1065tlr
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0f0300cfc0cc203f343fcd00f0803cd0c3343ccd033f00f3c0fcf000fc003c433cd
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1065t⟩
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tll.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tlr.values = true := by
  decide +kernel
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 23488239437
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0303c030f03c3c0ffc0fff03f3c033f03cfc0003c
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400cd0c3340ccd033f00c3103cf03f3c003f000f1
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc030303c0c033f003080cc20cf340fcd0ff3403c2
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 23552239437
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf0033c0ccf0fff03cfc03ff00c0f0fcf03c3c03cf003cc000303c0c003300c3c033f0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03c0c033f033083fcd0300803c20cf3430cd00f3400f1003f00cfc033c40fcd
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 23616239437
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f03c3c0f330000c0f0303f0c0ff30
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf03c3c00cf0fff00cfc0f3f00ffc0303c
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf343ccd00f3400f10fcf000fc033f030cd
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f0300cfc00030ff340cc200f080c03
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23744239437
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc03c203ccc0fcd0c33403cd0330800fc0c0f0033c0cfc000303c0c030f00ffc000f1
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 23872239437
noncomputable def c1070tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3303c00cf330f0000c0f0300c3c0303c
noncomputable def c1070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3730cd00f3400f1003f0c0fcf03f030cd
noncomputable def c1070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1070tll c1070tlr
noncomputable def c1070trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0803c20cf08fcc2033083cc2cf30bfcc2
noncomputable def c1070trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc033f30cfcff3303ccc3f33cfccfff33
noncomputable def c1070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c1070trl c1070trr
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1070t⟩
theorem c1070tll_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tll.values = true := by
  decide +kernel
theorem c1070tlr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlr.values = true := by
  decide +kernel
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1070tll c1070tlr (by decide +kernel) c1070tll_closed c1070tlr_closed
theorem c1070trl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trl.values = true := by
  decide +kernel
theorem c1070trr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trr.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c1070trl c1070trr (by decide +kernel) c1070trl_closed c1070trr_closed
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 24128239437
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf00f3c0c0f03ff03ffc0033c0cfc03cf03f3c030f0000c0f0303c3c0f3f0
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f00f083fcd033080f330cf3430cd00f3400f1003f00cfc033c40fcd
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 24192239437
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0303c00cf033f0000c0f0300c3c03ff0
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03c203ccc0fcd003c430cd00f340cc2
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 24256239437
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c0ccf00f3c0c0f03ff03ffc0033c0cfc03cf03f3c030f0000c0f0303c3c0f3f0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03fcc033f033cc03c203ccc03f30ff3433cd03f3430cd033f000f100f340cc2
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 24384239437
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343c23337ccd03c43f103343cd
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 24704239437
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cfcc0030f0c0330f3c0f3c
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f030c3c3ff34ccdf334fcd0f08f3f
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 24768239437
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcd03083c2f3343cd03c40cd3334fcd
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 24832239437
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c2030ffcd3337ccd3f34302
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 25088239437
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcffcd3337ccd3f343c2
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 25344239437
noncomputable def c1079tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1079tll c1079tlr
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f03cc3f3ff34ccdf334fcd0f08f3f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tll.values = true := by
  decide +kernel
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tlr.values = true := by
  decide +kernel
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 25408239437
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f03cc3f3ff34ccdf334fcd0f08f3f
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 25472239437
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0f30fcffcdf334fcd0f08f3f
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 3853063437
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c40fc00c3c3030f30fc
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fff08ccef33b3c2f3f40020f08fc2
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 2589063437
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d03f30fc00c3c3030f3c31
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fff08cce0f0b3c23f0bcce
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 3869063437
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40f1c3c7c3dc3f0c3c03f3c3000c0c3000f3c31
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f333bccecc3f3c23f0b0c2f3f40c20f0bfc2
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 7709063437
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313ff3ffcf0c7cfcfcf00fc33f03fc
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3df3c7ff130f4f3d
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fff3830f3c3fccefff43c23338fce
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 14109063437
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df3c0c3c00c3c3033c00fc
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cfc3c20ff4ffdfff4cce
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 16669063437
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40f1c3c7c3dc3f0c3c03f3c3000c0c30c0f3c31
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f333bcceccff3c23f0bcc2f3f4cc20f0bfc2
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 20509063437
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c43fc03f0cfcf3f0ffc
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3df3c43f1ffc7f3d
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0f08ccef33bfce
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 21789063437
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffc33f3cfc0ff3ffc
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfdf3f4f3dffc4c3df0f7f3d
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0f08ccef33bfce
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 3885063437
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c40fc00c3c3030f30fc
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fff08cfef3fb3c2f3f70020f08fc2
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 1341063437
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d03f30fc00c3c3030f3c31
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfff08cfe0f0b3c23f0bcfe
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 2621063437
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f70fcf0c4c3c00c3c3003f00f1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3f0bfc2f3f43c2cf08cfe
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 7741063437
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc0cf0f3cfcf0cfc
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7ff1fcc40f1f3c7c3d
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfefff43c233f8ffe
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 14141063437
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7c3c00c3c3030f00fc
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe33f7cfd0f0bcfe
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 15421063437
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0f0bcfef0f7c3103c4c3c00c3c3003f0cfd
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 16701063437
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0f0bcfef0f7c3103c4c3c00c3c3003f0cfd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 20541063437
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff33f7cfd03c43f1f0f43c2
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 21821063437
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcffdfff7cfdf0f4cfd0ff43c2
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 77071437
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003ff0bc0ecf0bcfd0f08fc2c3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 141071437
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f70fc00c40f100f0c3c00c0c30f0c00fc
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00cfc2ff08c0ec3083c233f7cfd030b3c2
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 205071437
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ffc2f03b3c200083c23f08cfd03c70f103f0030f0c0c3cc3f3cfd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 269071437
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000cfc20f0b3c2ff08cfd03c70f103f0030f0c0c3cc3f3cfd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 397071437
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c3c233f7cfd30380fc03c7c3000c0c3030f00fd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 717071437
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3f00f1c3c4c3c00c0c30f0c00fc
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ff08c0ef03b3c233f7cfd0f08fc2
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 909071437
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c40fc00c3c3030f30fc
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cffc20f0b3c23f0bc0e
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 1165071437
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70fc03c70f1c0f0c3c00c0c30f0c00fc
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cffc2303bc0e0f0b3c2f3f4cc2f308fc2
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 3869071437
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038c0fcf0b0020f08fc2c3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 7709071437
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f3038cfd0f0bc0e03c4c3c03f3c3000c0c3000f00fd
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 16669071437
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f4c0fc003c4f0f10c0f3303c000c3c0303c0c000fc
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc303fcc0fc0f3f3c03833ce00f0833c2ccf0b33ce
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 20509071437
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43c2f0380fc00c3c3030f00f1
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 21789071437
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f0f08c0ef0380f103f4c3c00c3c3003f0cfd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 173071437
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f70fcc0c40f1c0f0c3c00c0c30f0c00fc
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00cfc2ff08c3ef3083c233f7cfd330b3c2
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 237071437
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ffc2f0fb3c2c0083c23f08cfd03c70f103f0030f0c0c3cc3f3cfd
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 301071437
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c40fc00c3c3030f30fc
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ffc20f0b3c23f0bc3e
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 429071437
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00ccfdf3f43c2f0f00fc00c3c3030f00f1
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 557071437
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0f08c3e03f00f100c3c3030f0cfd
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 749071437
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0f0bc3e03f00f100c3c3030f0cfd
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 941071437
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0f0bc3e03f00f100c3c3030f0cfd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 1069071437
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcfd03c4cfd0f080fc33f0c3c00c3c30f0f3cfc
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 1133071437
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0f0bc3e03f00f100c3c3030f0cfd
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 7741071437
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc0cf0f3cfcf0cfc
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3efff43c2f0f83fd03c4cfdf3f4ffd
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 15421071437
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c4303c000c3c0303c0c000fc
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc008f3fdfcff7f0fdfc0f430fd3c3f433fd
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf3fefcffbf0fe3c0fbf03e3c3f833fe
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 20541071437
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33ffcfdfff00f133f43c2
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 21821071437
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03c4ffcfff03f1f3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfef3f83c23ff7ffdf0f8ffe
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1286679437
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4cf1f3c40fcc3f3c3000c303030f00f1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f3ce3f3bfce3f0bfc2f3f43c2cf083ce
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1309079437
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a6001ef342699807b4e49a61bcef2e01686f3bcb801a001ef340069800048c9a660001231334800018000000000600d3480001809b5400006000030003994
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb67799ec0000000ca0400b0f799ec4cd39de67b2d34e7799ecb4d2000e7b13348f799ec9a67bced390169ef3b4e44cd2000e7b2d348f799ec
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97039922404) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bceec6a699ef3b726b4d39de770400b6779dc100000194c093348f79dc1b4d23de77053368003da99a66000da94d368003da9000c3de7705334e779dc1
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13348f7484fb4d23dd213ed34e76e84f002d9dba13c0030f7484f34da000143d336800050f01a601ee8da699807ba360001bceed69334e76e84f
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97156052774) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28319954597) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x379d807bcef23de40018000), (unpackWindows 10 3 5 0xb02d39a66034d3369a6db4d299a40030000), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97039922404) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97156052774) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28319954597) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 1318679437
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe0f08cfdf3f43fe33c40fc03c7c3000c303030f3cf1
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1341079437
noncomputable def c1128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f000fcc03f030fcfc0c0303c000c3c0303c0c0f03c
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3c3c7f0f10c3f400f1c0ff0c3fcf0ff300f1
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1128tll c1128tlr
noncomputable def c1128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe0cffb33fe3cff8c3c2fc3f403c2c0f0bc3c2
noncomputable def c1128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffc03c0fcfc3f3fcfcf
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1128t⟩
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  decide +kernel
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 2560279437
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f70fcc0c40f1c0f0c3c00c0c30f0c00fc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cfc2ff08c0ff3083c233f7cfd330b3c2
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 3840279437
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3f0bfc20f0bcfdc00b3c2c3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 5184279437
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fff0b003cf0bcfd0f08fc2c3c70fc03c4c3c00c3c3003f0cfd
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 5312279437
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ffc2c00f3c200083c23f08cfd03c70f103f0030f0c0c3cc3f3cfd
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 5504279437
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c3c233f7cfdc00c0fc03c7c3000c0c3030f00fd
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 9152279437
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f40fc00c3c3030f30fc
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ffc2f00f3c2f3f70020f08fc2
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 9216279437
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f40fc00c3c3030f30fc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cfc2f3f43c2cf0bfc2
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 9536279437
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03f003103c403c00c0c30f0c0c3c
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303c3c203f4cfd0308c03
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 10176279437
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403d0cc40f130f43fc3ff0cfcfcf00fcf3f3ffc
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1137tll c1137tlr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fcccc3303083c2f0cc3fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c1137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fc0f3c3fff3f3ccff3303ff0f
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trl.values = true := by
  decide +kernel
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trr.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 10269079437
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0020f08c0e03f00f100c3c3030f0cfd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 11584279437
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3c2000c00f03f00f100c3c3030f0cfd
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 11712279437
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0f08003003c0f133f4c3c00c3c3003f0002
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 11904279437
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3c2000c00f03f00f100c3c3030f0cfd
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 11968279437
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c3c233f40c2000c0f103f003100f003030c3c3030f00fd
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 12032279437
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0f08003003c0f133f4c3c00c3c3003f0002
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 12544279437
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c3003c00fc
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fcfd03c43f133f43c2
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 12608279437
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3c200cc00f03f00f100c3c3030f0cfd
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 12672279437
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0f08cfd030803303c4c3c03f3c3000c0c3000f00fd
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
