import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c466M : Machine 4 := unpackMachine4 853159367
noncomputable def c466tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc25b30038e39e743096cc38e38e79d0c25b30000039e7400730938e2d851b001cc25838b6146c3096cc00038e79d0000058b60b61e240000072d852040c0000000560b6141c0000000000000800000000b60b602000001cc000158789001cc24038b6146c
noncomputable def c466tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x73096c000560c2d1cc25b00e2d830b400001d82d808c1500000060b602140400001c000008c150000006148105874c25b3182d839e741cc2470000001404c25b30015839e743096cc15838e79d0c25b30b60e39e743096cc38b60e79d0000000000008501
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 875302619208457844) c466tlll c466tllr
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc25b4ce38e38b793096d360e38e2de4c25b4c000e38b790000072d82d82d44c25b4c000038b793096d300e38e2de405896ce38b60b5101625b60e2d82d4473096cb60b60c2d1cc25b60e2d830b473096c560b60c2d01625b00e2d82d4400001c560b60b51
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x60b6141c0896cc74000000e160073090000001c080000000002147020000002d80851c0800074c000560b790000131582d82de4c25b4ce2d838b793096d32d838e2de4c25b4c015838b793096d360b60e2de400004cb60b60b79
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 875304462420511609) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518079769606491181) c466tll c466tlr
noncomputable def c466trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x96cc7582d838e2e25b31d00015838b896cc74015838e2e25b31d15838e38b896cc74b60e38e2e25b31d38b60e38b896cc74038e38e2e25b31d38e38e38b896cc74000038e2e00000060b60b6078000730e2d85202625b31d00038e38b896cc75838e38e2e
noncomputable def c466trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x700561e4cc873096c000e2d84e1cc25b60e39e4cc873096c560e793321cc25b2d839e4cc873096c000e793321cc25b00e39e4cc896cc74560b60e2e25b31d38e2d838b896cc75838b60e2e25b31d2d82d838b873096ce38e79332
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 679136722469391918) c466trll c466trlr
noncomputable def c466trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1624e2d851b820001cc000000242c01cc2582d82db6200730900560b6d8801cc24e2d82db6200058938b60b61b800001c01582d84e00000060b60b613873096c560e2d84e1cc25b38e38b613873096d838e2d84e1cc25b2d838b613800000182d87935a
noncomputable def c466trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x3096cc38b60b758cc25b3182d82dd633096cc15838b758cc25b30b60e2dd633096cc00560b758cc25b30038e2dd633096cc38e38b758cc25b30000015d630001cc2d82d8242c000058b614809433096cc00038b758cc25b31838e2dd63
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 126466934573323) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518079709479884878) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8094879481681950) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 4 6 0x2d85202d82d81582d860e2d838e2d800e2d800015838b61460b60e38b60e00560e2d838e15838e60e38e38e38e00e38e00038e00000e60b60b38b60b00560b2d838b15838b60e38b38e38b00e38b00038b00000560b602000002000000), (unpackWindows 8 4 6 0x1cc25b0000163096cc0001cc000589007309000007000000), c466t⟩
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tlll.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tllr.values = true := by
  decide +kernel
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 875302619208457844) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tlrl.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tlrr.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 875304462420511609) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518079769606491181) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trll.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trlr.values = true := by
  decide +kernel
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 679136722469391918) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trrl.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trrr.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 126466934573323) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 3) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518079709479884878) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 3) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8094879481681950) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 853159427
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303400dc037031fcf0031f0c733cc0f033cf3000003000cc000f0f3c
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cfcce3038cce00cccf203cb0f2fc3430dcc34f0d30cbcf2
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 853159467
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c7031f0c4f3c000033cccf3f3c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccccef338cf230c80f2c3cbcf2
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 853159487
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00c7031f0c733c3cf3c3c0000c3c0cf3f3c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f33b033f0cfcf2f03b0f2f0c80f233c8cce
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 853159527
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xea555cc0008164aaa401d802caa90076494aaa400000000400076294aaa40020a52aa90008494aaa4
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaba0740038002615000eaab985400000022810000a555d000004955740624e0000a040002aae281
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 962942768) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4132529558104a94a5563b132529558ec4800591e3b120000e08000004538200015714e08ec4a94a556
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2059552ec07649554bb002125552ec07629554bb0412592955810480b255601d8000122c00829554bb
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014843614550) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78309405) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x59564aaa9550164aab8b25494a529400140010000), (unpackWindows 5 3 5 0x1001d876240038000), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 962942768) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014843614550) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78309405) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 853159567
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cbf30dcc0c8330d3c037f00d3cc34f031f0cf0003100cf00000300f3c03c30cf0300d
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f3f00ccc0f3cc33b300e0c338c0333f3c83cf2cf3cbf0f2cc3c8f0f2033cbfcf2
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 856359207
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0df03430dcc3400dc0370310000031f0c4c0d
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfcce00cf033f3c8c0e03cb0f233c8cce
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 2142759207
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc7c0313c0c40331c0300003100003000000300c031
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fcc373032003c8330d0c034f00dfc034f30d
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c473tll c473tlr
noncomputable def c473trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce3f3cbfcf2cc0383cf23c3cbf0f2033cb3cf2
noncomputable def c473trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff003c030f30c3fc0f3300cfc033303ccc00f
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trl.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trr.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 8542759207
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x428c71d526e0016704000428c281000e0009454003c28c515000138518e14938000281000000004000039614628000f38518a00000002281
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a920016078ea4800038200000114e080005185382726e59ce70549bce739c1526e02ce705c9b80b39c1526e59ce705c9bce739c1
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965887084993) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a9339ce1780e480b385e3a9259ce1780e4967385e3a9339c2f480e4ce70bd2039202c2f48ea49670bd2039259c2f48ea480b385e
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d38512cc07516144b3001c58512cc0754e144b3001c59c289c0754e70a2701d4000122c07500b0a2701d459c289c0074e70a27
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61419763806) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006231030738) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9c2858527399673016739c0b3800b0851800140010000), (unpackWindows 6 3 5 0x700ea039275240038000), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965887084993) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61419763806) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006231030738) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14942759207
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8f0dfc3430d3037c0dcc3400dc0c7c31f3000003000cc000c700d
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03fc3cc03f0cff033f338033303b0f233cbcf233380f3
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 21342759207
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x149b0a05493800028100000008a040004293638000000004000039613628000f4a4d8a00005293638
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39202c29380004d853823a920016078ea48000382000f49b1454000426c71d000149b1c740000045382
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533589) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c585269c075000048b01d402c269cea4d294a4e03925852938ea4c294a4e03930a529380e4d294a4e
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d4a4d2cc00742934b301d54a4d2cc00716134b3001d0a5269c07552949a7001d4a5269c07542934b3
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31476763047) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006253460046) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a5214a1614a5270a4cb0980b0a4d800140010000), (unpackWindows 5 3 5 0xe01d475240038000), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533589) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31476763047) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006253460046) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 869159527
noncomputable def c477tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc0f3f000fc03cf03f3c0c3f03c3c00cf0303c00000003c030f0333c0
noncomputable def c477tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f00cfcffcf030fccc3f03f3ccfcf3ffc0cff00ffc03c0f0ff3c
noncomputable def c477tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c477tlll c477tllr
noncomputable def c477tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fc3cff3c3fcc0ff0c3fc0cff0fcfcff3f03cfc333f3ccfccf3f003fc
noncomputable def c477tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c40f31ffff00031c00c43ffccfff0cffc03ff30ffcf3ff0fffc
noncomputable def c477tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c477tlrl c477tlrr
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199932) c477tll c477tlr
noncomputable def c477trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0d0fc370f0dcc0340f0d33c34ff31ffcc43f3133cc7cf31cfcc4300d
noncomputable def c477trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33c83cf2033cb0cf2333cb00f2303cb30323fc37ff0d003cbc0f2
noncomputable def c477trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c477trll c477trlr
noncomputable def c477trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fbfcfef33f83cfecf3f80cfec33f830fe3f3cbfcf2cc3f8ccfe
noncomputable def c477trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fcfcff3f0fcc0ff3c3fcc03f3c0fcf3ffeccff83ffe300ccc3f3
noncomputable def c477trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c477trrl c477trrr
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c477t⟩
theorem c477tlll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlll.values = true := by
  decide +kernel
theorem c477tllr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tllr.values = true := by
  decide +kernel
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c477tlll c477tllr (by decide +kernel) c477tlll_closed c477tllr_closed
theorem c477tlrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrl.values = true := by
  decide +kernel
theorem c477tlrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrr.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c477tlrl c477tlrr (by decide +kernel) c477tlrl_closed c477tlrr_closed
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199932) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trll.values = true := by
  decide +kernel
theorem c477trlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trlr.values = true := by
  decide +kernel
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c477trll c477trlr (by decide +kernel) c477trll_closed c477trlr_closed
theorem c477trrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrl.values = true := by
  decide +kernel
theorem c477trrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrr.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c477trrl c477trrr (by decide +kernel) c477trrl_closed c477trrr_closed
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 885159227
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf233fbcfe03cb0f23037c0d30c8cf2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 885159267
noncomputable def c479tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0033c0ccf00c3c00000003c0c0f03c3c0
noncomputable def c479tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c3cc00f3303cc30f3033cc
noncomputable def c479tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259008) c479tlll c479tllr
noncomputable def c479tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc7cf310fcc70f31c00c4f03103cc4cf31
noncomputable def c479tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc34cf0df3c340f0dffcc4300dcc0370f0d
noncomputable def c479tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c479tlrl c479tlrr
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c479tll c479tlr
noncomputable def c479trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c8c0f2f03c800f23fc37ff0dcc0cb00f2
noncomputable def c479trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fbfcf2003fb3cf2333cbccf20f3c8fcf2
noncomputable def c479trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c479trll c479trlr
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcf03f330fccc0333f3fbfcfe00fcc3cfe333fbccfe033fbc0fe0c3fb30fec33fb3cfe
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c479t⟩
theorem c479tlll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlll.values = true := by
  decide +kernel
theorem c479tllr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tllr.values = true := by
  decide +kernel
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259008) c479tlll c479tllr (by decide +kernel) c479tlll_closed c479tllr_closed
theorem c479tlrl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlrl.values = true := by
  decide +kernel
theorem c479tlrr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlrr.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c479tlrl c479tlrr (by decide +kernel) c479tlrl_closed c479tlrr_closed
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trll.values = true := by
  decide +kernel
theorem c479trlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trlr.values = true := by
  decide +kernel
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c479trll c479trlr (by decide +kernel) c479trll_closed c479trlr_closed
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 885159347
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3033ccccf30c3cc00f3303ccf0f30f3c00cf0333c030f00000000f0303c0f0f03f3c0
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c340f0dc3c34300d3fcc7ff31cc0343f3133cc7cf3103cc40031c00c4f031c3cc73f31
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c83cf2cf3c8ccf2033cb0cf2f33c8c0f2003cb00f2ffc343f0dcfc34ff0dcc0cbc0f2
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3c0fccc3f3300ccfcfeff3f803f30f3f8ccfef33f80cfe0c3fb30fec33fb3cfe
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249613) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249613) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 885159367
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d3ffc4300d3cfc40f310cfc43ff1000c40fcc33f3003cc000000fc030f30f031
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3cfff80ffe0fff8c033cc3f80cf20c3fb3f3203cc83f32003cb33fe
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 885159427
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73fc3ff3ffc33f3cfc0003c00f0f03fc
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf233fbcfe03cb0f23037c0d30c8cf2
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 885159467
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c7031f0c4ffc00003fccff3ffc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8cf230c80f2c3cbcf2
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 885159527
noncomputable def c484tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f0333c03cf03f3c030f03c3c00000003c0c0f0033c0
noncomputable def c484tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff303fc30ff3c3fc3ff03ffc0f3f003fc0cff0003fc
noncomputable def c484tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c484tlll c484tllr
noncomputable def c484tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc000c43ffccfff0fffcc3ff0cffc3cff3f3fc03ff3cffc
noncomputable def c484tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0373f313fcc7ff3133cc7cf313c0c40f31c3cc43f31
noncomputable def c484tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c484tlrl c484tlrr
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c484tll c484tlr
noncomputable def c484trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c8ff0dffc373032f3c343f0d03c370f0d33c373f0d
noncomputable def c484trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fb3cf23f3cbfcf2333cbccf2f03c80cf2c33c83cf2
noncomputable def c484trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c484trll c484trlr
noncomputable def c484trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff8fcfeff3f833fef33f83cfe033fb0cfe333fb3cfe
noncomputable def c484trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcc0ff3c3fcccff3c0fccc3f3cfff8c03300fcfc3f3
noncomputable def c484trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c484trrl c484trrr
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c484t⟩
theorem c484tlll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlll.values = true := by
  decide +kernel
theorem c484tllr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tllr.values = true := by
  decide +kernel
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c484tlll c484tllr (by decide +kernel) c484tlll_closed c484tllr_closed
theorem c484tlrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrl.values = true := by
  decide +kernel
theorem c484tlrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrr.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c484tlrl c484tlrr (by decide +kernel) c484tlrl_closed c484tlrr_closed
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trll.values = true := by
  decide +kernel
theorem c484trlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trlr.values = true := by
  decide +kernel
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c484trll c484trlr (by decide +kernel) c484trll_closed c484trlr_closed
theorem c484trrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrl.values = true := by
  decide +kernel
theorem c484trrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrr.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c484trrl c484trrr (by decide +kernel) c484trrl_closed c484trrr_closed
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 885159547
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe57cdaa400035e2281000e0009454003b5e251501d536c66914938000281000000004000004daf10001d402be6900000002281
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d536bd22cea4be6d8be3a9319b62f8075000048b3a920015e780003e6d79e3a920000e0800000453820000f114e08000466d79e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996357801) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8ccaf9cdb19b5e02be336be6d000ad7880010000), (unpackWindows 4 3 5 0x1d475240038000), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996357801) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 8574759207
noncomputable def c486tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x859259e1d013049678740559259e1d00ea49678740000000004000039678728000059e1d001049678740
noncomputable def c486tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0009454000000228100013c38a05493800028152760031d4209d800c750b2760031d4209d8000281
noncomputable def c486tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3119377778496) c486tlll c486tllr
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3a92063a1b609d8005a4db2760016936d6b4f0eb2555ad3c3ac9616b4f0eb255276001693410b4f0eb25b2613c3ac94eab4f0eb2552613c3ac940004f0e81d01d53c3ac940084f0eb2582613c3ac9530b4f0eb25
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022420245) c486tll c486tlr
noncomputable def c486trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a920016678000004538200018714e0ad64818e86d4c12063a1b5564818e86d8592063a1b4ea48000382
noncomputable def c486trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d4000122c10480059ee4c1200167ba16480b3de23a9202cf78810480b3de2559202cf78ad6480b3de2
noncomputable def c486trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306878021042) c486trll c486trlr
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ac59e12ed56b16784bb85ac59e12ec10b16784bb002059e12eceab16784bb4c2c59e12eec98000c4bb526000312ee098000c4bb826002cf09c07500b3c27002002cf09d49800b3c27b26002cf09c07516784bb
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1355599054359) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69929068653) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x59e0059cf0e001800140010000), (unpackWindows 22 3 5 0x2c9dc13b52776b5a16b2ad64c2c0858eab59308260a4c000800eab5930b25564a609041275240038000), c486t⟩
theorem c486tlll_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tlll.values = true := by
  decide +kernel
theorem c486tllr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tllr.values = true := by
  decide +kernel
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3119377778496) c486tlll c486tllr (by decide +kernel) c486tlll_closed c486tllr_closed
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022420245) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trll_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trll.values = true := by
  decide +kernel
theorem c486trlr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trlr.values = true := by
  decide +kernel
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306878021042) c486trll c486trlr (by decide +kernel) c486trll_closed c486trlr_closed
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1355599054359) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69929068653) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 21374759207
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x159b0a05493800028100000008a0400046b3638000000004000039633628000f5acd8a000056b3638
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39202c6b380004d853823a920016278ea48000382000f59b1454000466c71d000159b1c740000045382
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533589) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c58d669c075000048b01d402c669cea4d6b5ace039258d6b38ea4c6b5ace03931ad6b380e4d6b5ace
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d5acd2cc00746b34b301d55acd2cc00716334b3001d1ad669c07556b59a7001d5ad669c07546b34b3
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31481092519) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006253595342) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ad635a9635ad671accb1980b1acd800140010000), (unpackWindows 5 3 5 0xe01d475240038000), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533589) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31481092519) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006253595342) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1025959207
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf33303cb03303cc30d0cc4c0d3f0000033003c000c4f0d
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1093159227
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330340f20f38031000000c0330cf1
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1093159267
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303c800e0f38cf100000cc00c4c0d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1093159327
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30f38f0d03cb0333fc403133c40cc00003000f30c0d
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1093159347
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30f38f0d03cb0333fc433133c43cc00000cc00c4c0d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1093159367
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cc80f20f38cf100000cc00c4c0d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1093159427
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0d03c83ce03f00310003c0030f0cf1
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1093159447
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20f38cf100000fc00c4c0d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1093159467
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d33c4c31f0c7cf100c40fcc3f003c0003000c0f3031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b033cf3bcce0f38fcec338c0e0338cf203cb0f2f3c8cce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1093159527
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce3c340f2c0ccff10cc4cf10ff00000f000fc00c4c0d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 2376359207
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c83cec0ccc0d000003133c40cd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 15176359207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3370cd3337c0dc034c0d0337cf1c3c4cf1c0c4000300003103c400d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03fff3b3ce3f38033ffcb3f23fcbcf2c3c8cf20fc83ce
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1099559207
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cec0cc0f200380ce33c4c0d000003130c4032
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1109159207
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03303c83ceccccff13034031000030033c4f0d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1112359207
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03303c83ceccccff13034331000003133c4f0d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1115559207
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cc80f20f38ff1000003133c4c0d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
