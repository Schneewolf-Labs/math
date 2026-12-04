import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1214M : Machine 4 := unpackMachine4 4673835497
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccbc032fc0cbf0cdf0334f0cd00f3400c1fc0f0f0fc0c3c00030cc0c3f030cc0f0c0cd
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3ff00ffcccc0f330cc3f3333fc0cc33330cfcbc0f23c3cbf0f23c0ccf333
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 8513835497
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33403cd00307fc3c3c3f0f0cd0f0f3f03c030f030f0000c3f0303c0f0fc3c
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ff00ffcccc0f330cc3ff0330cccff0f200cc8f0f20cfc8f333
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 9793835497
noncomputable def c1216tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x172d995555a815380000077a36a04c4172d99400da815385cb6650d56a054e000001de41a813100000000000000c0172d9940000003000000070000034c4000001ce8da81310
noncomputable def c1216tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2577a36a02d3000095de41a80b4c0002573a36a02d3172e75e039c7a3405cb6658d56a054e172d994e8da815385cb6657a36a054e000095c00000cb4c
noncomputable def c1216tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1670159675857311032) c1216tllll c1216tlllr
noncomputable def c1216tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x5cb6653a355555a172d9963555555685cb6656a055555a172d9955555555685cb6650000d555a172d99400d5555685cb6650d555555a172d996055555568
noncomputable def c1216tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x5cb6656a03a355a172d995c7a3555685cb66500c3a355a172d994c3a3555685cb6650da81555a172d99556a0555685cb6658da81555a172d99603a355568
noncomputable def c1216tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1670159668201477480) c1216tllrl c1216tllrr
noncomputable def c1216tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1670159536981333352) c1216tlll c1216tllr
noncomputable def c1216tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x172e75e039c78b8c5cb9d70da80e2e3172e75d56a038b8c5cb9d78da80e2e3000095e36a03a37000025700030e8dc000095c36a03a37000025755a80e8dc172e75c000c38b8c
noncomputable def c1216tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x25700000c38b4000000030e71e250000006a039c789400000106a04da1d0000007906a01004000000e8da804010000000000d3687400000236a04da1d
noncomputable def c1216tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50177) c1216tlrll c1216tlrlr
noncomputable def c1216tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x96a03a36974000024e71e41a5d00000900c3a3697572e75e355a80e2d5cb9d70d56a038b572e75d555a80e2d5cb9d78156a038b400095de8da80e2d
noncomputable def c1216tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x9d72d96a05556a5675cb66055555a959d72d98d55556a5675cb64355555a959d72d90000036a5675cb64000355a959d72d90035556a5675cb65555555a95
noncomputable def c1216tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 674618340524218973) c1216tlrrl c1216tlrrr
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1670401979524320813) c1216tlrl c1216tlrr
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1670159599021905256) c1216tll c1216tlr
noncomputable def c1216trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x3107029d72d980e8d56a5675cb65c7a355a950095cb6a039c7a7675cb6636a055a959d72d97a35556a5675cb6436a055a959d72d955a8156a5675cb64c3a355a95
noncomputable def c1216trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2572e76a03a35da800002636a04d76a2572e700c3a35da800002400034d76a0000008da8041c0a75cb640000025322572e739c7905da800002506a04d76a
noncomputable def c1216trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 70497928962) c1216trlll c1216trllr
noncomputable def c1216trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x9d72d90d555a960a75cb6400036a5829d72d900355a9608000024030e7177a9d72d90da80e95ca75cb6556a03a5729d72d98da80e95c8000025a80e7177a
noncomputable def c1216trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x9d72d971e8da960a75cb64c3a36a5829d72d980e8da960a75cb64e8d56a5829d72d981555a960a75cb6635556a5829d72d96a055a960a75cb65e8d56a582
noncomputable def c1216trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2836342342956787074) c1216trlrl c1216trlrr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 674618340524218218) c1216trll c1216trlr
noncomputable def c1216trrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x25780e71e40bc000000c3a36a02700000080e8da809c02572c000000c0f0000006a04da240c000000c39c7890300000080e71e240c000001c7906a027
noncomputable def c1216trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x900030e717cb9d72ce8da8193b2e75cb7a36a064ecb9d72e055a8193b2e75cb0036a064ecb9d72c355a8193b2e75cb5556a064ecb9d72e355a8193b
noncomputable def c1216trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 836951274720270651) c1216trrll c1216trrlr
noncomputable def c1216trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2e75cb8d555a819cb9d72d55556a0672e75cb81555a819cb9d72c00d56a0672572e755a80e717c00002636a039c5f2e75cb0000da819cb9d72c35556a067
noncomputable def c1216trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x95cb71e8da827c02572e03a36a7830095cb71e8da9e0c02572dc7906a7832e75cb3a355a819cb9d72de8d56a0672e75cb6a039c65ec02572cc3a36a783
noncomputable def c1216trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 836951388559155303) c1216trrrl c1216trrrr
noncomputable def c1216trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 674618293147114591) c1216trrl c1216trrr
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 221677827) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2836342313831455381) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 53 4 6 0x39c7a36a03a300c3a37a36a03a36a08d56a08156a05556a00d56a07906a00036a080e71e6a039c00c39c71e8da80e8da30e8da7a355a3a355a6a055a8d555a81555a55555a0d555a00355a71e41a0000da71e8d580e8d530e8d58da81555a8150da8157a35553a35556a05558d55558155555555550d55550035550000d58da81341a8130000d339c7908da80e55a80e0da80e00030e00000c000003000000), (unpackWindows 8 4 6 0x2572e79d72d95cb9d70002572e75cb0095cb000009000000), c1216t⟩
theorem c1216tllll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tllll.values = true := by
  decide +kernel
theorem c1216tlllr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlllr.values = true := by
  decide +kernel
theorem c1216tlll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1670159675857311032) c1216tllll c1216tlllr (by decide +kernel) c1216tllll_closed c1216tlllr_closed
theorem c1216tllrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tllrl.values = true := by
  decide +kernel
theorem c1216tllrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tllrr.values = true := by
  decide +kernel
theorem c1216tllr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1670159668201477480) c1216tllrl c1216tllrr (by decide +kernel) c1216tllrl_closed c1216tllrr_closed
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1670159536981333352) c1216tlll c1216tllr (by decide +kernel) c1216tlll_closed c1216tllr_closed
theorem c1216tlrll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrll.values = true := by
  decide +kernel
theorem c1216tlrlr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrlr.values = true := by
  decide +kernel
theorem c1216tlrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50177) c1216tlrll c1216tlrlr (by decide +kernel) c1216tlrll_closed c1216tlrlr_closed
theorem c1216tlrrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrrl.values = true := by
  decide +kernel
theorem c1216tlrrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrrr.values = true := by
  decide +kernel
theorem c1216tlrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 674618340524218973) c1216tlrrl c1216tlrrr (by decide +kernel) c1216tlrrl_closed c1216tlrrr_closed
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1670401979524320813) c1216tlrl c1216tlrr (by decide +kernel) c1216tlrl_closed c1216tlrr_closed
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1670159599021905256) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trlll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trlll.values = true := by
  decide +kernel
theorem c1216trllr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trllr.values = true := by
  decide +kernel
theorem c1216trll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 70497928962) c1216trlll c1216trllr (by decide +kernel) c1216trlll_closed c1216trllr_closed
theorem c1216trlrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trlrl.values = true := by
  decide +kernel
theorem c1216trlrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trlrr.values = true := by
  decide +kernel
theorem c1216trlr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2836342342956787074) c1216trlrl c1216trlrr (by decide +kernel) c1216trlrl_closed c1216trlrr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 674618340524218218) c1216trll c1216trlr (by decide +kernel) c1216trll_closed c1216trlr_closed
theorem c1216trrll_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrll.values = true := by
  decide +kernel
theorem c1216trrlr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrlr.values = true := by
  decide +kernel
theorem c1216trrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 836951274720270651) c1216trrll c1216trrlr (by decide +kernel) c1216trrll_closed c1216trrlr_closed
theorem c1216trrrl_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrrl.values = true := by
  decide +kernel
theorem c1216trrrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrrr.values = true := by
  decide +kernel
theorem c1216trrr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 836951388559155303) c1216trrrl c1216trrrr (by decide +kernel) c1216trrrl_closed c1216trrrr_closed
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 674618293147114591) c1216trrl c1216trrr (by decide +kernel) c1216trrl_closed c1216trrr_closed
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 221677827) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 3) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2836342313831455381) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 12353835497
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0f0fc0f3c0fcf03cfc0ff300c3c0fc30000c0f0303ccc0f0f0
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3200cc833cd0ff3430320c3343ccd3cff0fffc0030403cd
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0f03c000f0c03cf00f000cc0c330fcc833f20ffc80f33
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cffff3fff0ffc33ffccffcc3c0f0fff03c030f3cc3cff0f
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 14913835497
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcfcff2f0cc332ff37c3233c8333
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 17473835497
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f0cdfc33403cdfc0f0f0fc000c3f0300c3c000c1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33ffc0fc333f3ccfff0333c3cbf0f20cfc80f33
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 21313835497
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f00cc833f203ccc00c1000c030f03c3f003cd
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 833835537
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c0cf00fc3c3c
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccf23fc83cdfff00c10f04332
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 2113835557
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0f3cfcfff03f000c00f033c0ff0
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff20ccc33233343cd3f34cf2
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 8513835557
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff20ccc3320f34fcd33c80c1f3f3ffcf0f003033c0ff0fcf0ccd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 9793835557
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf23fc83333f340320334ccd0f34332
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 11073835557
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c8ff20ccc03233343cd3f34332
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 21313835557
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fcf3cfcfff0ff000c00f033c3c3c
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff20ccc33233343cd3f34cf2
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 22593835557
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff20ccc3320f34fcd33c80c1f3f3ffcf0f003033c0ff0fcf0ccd
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 23873835557
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffc30f3c3c00c0cf03fc0f3c
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33c8ff20ccc33233343cd3f340f2
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 837035577
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fcf3f303c00c0cf03fc3c3c
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccce3f38cf203043cd0cc8ff2
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 843435577
noncomputable def c1230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033403cd0030700c100334f03c3c3f030f0000c03030cc3c3f0fc
noncomputable def c1230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f20cfc8c332f0cc830f2c00c8033230f37c3cd000cb0332
noncomputable def c1230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1230tll c1230tlr
noncomputable def c1230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cecc33833ceccf38c0cef033b000e3cfcbf3f23003830ce
noncomputable def c1230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccfcf330fccf3f3303ccf0f33c0cccc333f0ccccf33
noncomputable def c1230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1230trl c1230trr
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1230t⟩
theorem c1230tll_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tll.values = true := by
  decide +kernel
theorem c1230tlr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tlr.values = true := by
  decide +kernel
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1230tll c1230tlr (by decide +kernel) c1230tll_closed c1230tlr_closed
theorem c1230trl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trl.values = true := by
  decide +kernel
theorem c1230trr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trr.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1230trl c1230trr (by decide +kernel) c1230trl_closed c1230trr_closed
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 853035577
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f033c3cf3f3c3fc0c3c00c033033c3c3c
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce3338fce03c8cf203043cd0cc8ff2
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 859435577
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330c38cce3f38cf20f340320cc8ff2
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 869035577
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83333fc833233c8cfe0307cfcfff0ff000c0cf0f0f03cd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 885035577
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccfe0ff8ffe33c83f20f043cd0cc8ff2
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 888235577
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83333fc833233c8cfe0307cfcfff0ff000c0cf0f0f03cd
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 891435577
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c0cf03fc0cfc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fe3ff8ff20cc8cf20fc8cfe
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 9793835597
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1fff0001fcf3ff0f0f3cfcf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf00cccf23fc83330cc803230c83cd0334ccd3f34f32
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 22593835597
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fc833233c83330307cfcfff0ff000c0cf0f0f03cd
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 2177835297
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c332c00cc0332c0f37c3cdc0cc800c1c030730f0000c030f0f003003cd
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfcf33f3fcfcfcf333fccc0f333c0cff033c3ccfff33
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 2177835337
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c0f330000c0f0303f0c0ff30
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3333cf0cf0333cc0c0cfc03ff0f0033c30c
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc803cd03f3430cdf3f3000c100f043ccd
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c030f03ccc33f30ffccf0cf
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 2177835397
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c33cf033fc0cc0f330030403cd000c030f0f00300332
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 2177835497
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc03cd00ccbc03c000c030f0003073033
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 2177835537
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ff000c1f03f0fff0f00f3c3fc03fc033f03cfc0f0f0000c030f000fc03ff0
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c0f0f0cfcc3ff33c33c033203cc80fcd00f3433cd0ff340f33
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 4744235217
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbc0cd00f370001000c330300c3c000c1
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f3fc03c0f33f0038f333fcccff0f3
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 4747435217
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd0030700c10033430f0000c03030cc0c330f0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e00ccb0332f0ccb003200f3703cdf0f37c032
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33c3ccfcf333fccff333c0ccfc3333cccc0f33
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c03ff00f3c33f33f3cc3cff0f30cfcff3f3
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 4750635217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00ec00cf0332f0f340332f0ccb00c100f3730f0000c030f00030703cd
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfcf33f3fcfcfcf333fccc0f333c0cff033c3ccfff33
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 4760235217
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400c100034300d0c3c0f001000c03030cc0c3f001
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e300cbc03200cc803cd00334c0cdf03340032
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc03330ccccf3330c0ccf0333c03bf00e000cff033
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf0c03cf00ffc03c33f30c3ccf0f3fc3cc000f
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 4766635217
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33c33cf033fc0cc0f3300f340332000c030f000307c00e
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 4773035217
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33c33f3fc03c0f333cccff333fc3cc033200f37c032003040030cc0c030f0f0337c03e
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 4776235217
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33fc03e03ccc33f30030403cd000c030f0cc0040332
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 4782635217
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc0332f00f800c1000c030f000f373033
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 4798635217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc803cdf00c800c1000c330300c3c3c0cd
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f3fc03cf0f33cccff33303ccff0f3
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 8577835257
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3073c1cc04f0cc0040c1ffc3cf03fc3f3000c3c3033c0c0c
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30f3fcfc0ffc3cf320cccc320f34fcd0cc8cf3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 8577835277
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd300c8c0cdccc3000c1f0334f00cfc03030f0000c33030cc030330c
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03cf0cf3c3cff0f30cfccf333fcccc333300cc8c0f2ccccc0f33
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
