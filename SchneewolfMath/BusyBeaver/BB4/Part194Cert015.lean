import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1410M : Machine 4 := unpackMachine4 21790815237
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc33ce0ff383cfd3ffc430fd00fc8f0f13fc3000f1f3fc00030f00c3c3f03c0300cf1
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 23070815237
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b34000372c01e200010310d8800040c3cd0000dcb1b140000180000000006010e400001803c500000602687000040c
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4362000d68668700035a101e2000d68400000032819b7601af340079806b4649b6601ad1900038003895
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33689091280) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba5ce09b368d799ed00000194e080038d799ed000e35d3774f368d74ddd6cda35d3774f368d799ed
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6cd035d2edc0000d74b9f3cd035d2edc003806ba469b66ba5da88f34006b6ba6cd001adaea686806ba46
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32663762594) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2647444699309) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ae801ac0018000), (unpackWindows 12 3 5 0x9b6603cd0d880f19a1cd9b4f36cd0d6cd079a00038000), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33689091280) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32663762594) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2647444699309) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1342815237
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff80fcf3c3c430fd00fc800cc00f30000c000c3c0303c03000f1
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 2622815237
noncomputable def c1413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c430cccc33000f130030f00c000c30030f00c3f00c
noncomputable def c1413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff7f0fd00ff703fd0c3f730fdf03c4f0f1fc3c4f0fd
noncomputable def c1413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1413tll c1413tlr
noncomputable def c1413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff8f3f2fcfc833fef0fc833f200fcb03f230fcb33f2
noncomputable def c1413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcff80fcfc3f3fcfcf
noncomputable def c1413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c1413trl c1413trr
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1413t⟩
theorem c1413tll_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tll.values = true := by
  decide +kernel
theorem c1413tlr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tlr.values = true := by
  decide +kernel
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1413tll c1413tlr (by decide +kernel) c1413tll_closed c1413tlr_closed
theorem c1413trl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413trl.values = true := by
  decide +kernel
theorem c1413trr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413trr.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c1413trl c1413trr (by decide +kernel) c1413trl_closed c1413trr_closed
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 7742815237
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f00c3fc33c3f0000c3c03003cc3cff0
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fff83cfd033c4fff10c3f403f2
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 9022815237
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf34006bc5401e200010330d8800040c9a30000dcb1b140000180000000006030e400001803c500000601187000040c
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118700035a10000bad8a040038003895000ebada2566d98d7546c01e235d77626d88d75dd801e635d51b00000003281
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869384957012) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b342eb65e13cdabaee715b36aebb9c53cd0bad9785b36aeb68adc362000d68518680038ad3cdabada2b4003aebb9c5
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a3035d6cdd186806bac6000035d6c7e68c006b6ba00015b14e08079d6cb6a29b675b2da88003806bac6
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346486177) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2eb61aea01ac0018000), (unpackWindows 13 3 5 0x4d189b6603cf0d880f1461c8c35b369e6d6cd079a00038000), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869384957012) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346486177) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 14142815237
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c733cc003c700f13c030c0cc000c3c030c003033cc
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfffccff80fffc3ffcc3f2cc3f403f2c0fc833fe
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 15422815237
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f10c3f7c0f1fc33000f13c3c4f00cfc033c030000c30030f0030f0cc
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffbf3fe0fffcf3f2fcfcbf3fd0cff4f3fd00fc833fe
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 16702815237
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0c3f403f20cff800f1000c3c0303c030f0f1
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 20542815237
noncomputable def c1419tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6dbed0b0ef9b6fb42ce3e60001030079b6fb40c0000dbef07000036fb180f7200001030f3400001800000000060390400001807cd00000600079800040c
noncomputable def c1419tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bdedbef0f1ef7b6fbc3c001edbef0f0077b6fbc3c03dedbef0f31ee00038340000dbef0f11ee00038349be6dbed0b38f9b6fb42ca7b8000e0d0003b6fbc3c
noncomputable def c1419tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128616600620) c1419tllll c1419tlllr
noncomputable def c1419tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x47b8dbef0f29ee36fbc3c7be6dbef0f26f9b6fbc3ce3e6dbef0f0079b6fbc3c03e6dbef0f1f37b6fbc3ce3dedbef0f0f37b6fbc3cf71edbef0f0ef9b6fbc3c
noncomputable def c1419tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f37b6fba4cf71edbee9326f7b6fba4ce3dedbee930f37b6fba4c03dedbee930ef7b6fba4c000edbee930007b6fba4c01dedbee931ef7b6fba4c
noncomputable def c1419tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3431199652924) c1419tllrl c1419tllrr
noncomputable def c1419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2677835545660) c1419tlll c1419tllr
noncomputable def c1419tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e836dfdb0efa0db7f6c3cd036dfdb1f340db7f6c01e836dfdb1f8f006de5c9e3c01b797018f006de5c3d3c01b7971f4f006de5c3e3c01b797398f006de5c
noncomputable def c1419tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3c0db7f6c7cf036dfdb1efc0db7f6c9bf036dfdb38fc0db7f6c01f036dfdb00fc0db7f6c9be836dfdb38fa0db7f6c003036dfdb0efc0db7f6c
noncomputable def c1419tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128707551084) c1419tlrll c1419tlrlr
noncomputable def c1419tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000e654003df63995e63cdbed7c0000000328100017d8ca04f8f36fb5f07e3cdbed7c1f4f36fb5f09a3cdbed7c0f4f36fb5f0063cdbed7c278f36fb5f0
noncomputable def c1419tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7df6b9b53bdf7dae6d7dc780039b5001f7dae6d4077df6b9b57be6000da866f980036a101e6000da840f980036a13be6000da878f980036a1
noncomputable def c1419tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4245575186081) c1419tlrrl c1419tlrrr
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4246663298924) c1419tlrl c1419tlrr
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2649726836316) c1419tll c1419tlr
noncomputable def c1419trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7be97dadbe66fa5f6b6f901e97dadbe40fa5f6b6f93be97dadbe7dc7df6b9b53cd17dadbe4f37df6b9b59bdf7dae6d78f7df6b9b57cdf7dae6d5f345f6b6f9
noncomputable def c1419trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3dcc5f6b6f900000194e0b8fc5f6b6f93cf17dadbe5f3c5f6b6f93bf17dadbe5efc5f6b6f900317dadbe407c5f6b6f903f17dadbe66fc5f6b6f9
noncomputable def c1419trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3915499615993) c1419trlll c1419trllr
noncomputable def c1419trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e01b6f38077806dbcea7b801b5f0b1ee006d7c2000e01b6f3a6f9ed6d7a2e3e7b5b5e88ef9ed6d7a201e7b5b5e880f9ed6d7a27be7b5b5e891ee006d7c2
noncomputable def c1419trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77ed6d7d203dfb5b5f4bdc7806dbce000fb5b5f48007ed6d7d2e3de01b6f38f37806dbce3bde01b6f39ef7806dbce9bde01b6f39f37806dbce
noncomputable def c1419trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66438224846) c1419trlrl c1419trlrr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 113660802) c1419trll c1419trlr
noncomputable def c1419trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3dfb5b5f88ef7ed6d7e2000fb5b5f88007ed6d7e201dfb5b5f89f37ed6d7d2f71fb5b5f4b8f7ed6d7d27bdfb5b5f4a6f7ed6d7d23cdfb5b5f480006d6d7e2
noncomputable def c1419trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26f9ed6d7e2e3e7b5b5f880f9ed6d7e23be7b5b5f89ef9ed6d7e27cdfb5b5f8bdc7ed6d7e29bdfb5b5f8b8f7ed6d7e23cdfb5b5f88079ed6d7e2
noncomputable def c1419trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128136820706) c1419trrll c1419trrlr
noncomputable def c1419trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9bde36df6ff8f78db7dbf03de36df6fcef78db7dbf7bde36df6fc0038db7dbf001e36df6fc0000db7d9fa7b9b5b5f8b1ee6d6d7e2000036df6fc0778db7dbf
noncomputable def c1419trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ee0db7dbfc7b836df6fe6f98db7dbfe3e636df6fd1ee0db7dbf03e636df6fcef98db7dbf7cde36df6ffdc78db7dbf01e636df6fdef98db7dbf
noncomputable def c1419trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045704703423) c1419trrrl c1419trrrr
noncomputable def c1419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1232233486306) c1419trrl c1419trrr
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028625192914) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128122132917) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdbec6db806dbed77d8c0018000), (unpackWindows 48 3 5 0xe63d3c79f8f1f1e063cfa78f4f4d1ec7b94f711ee7b987cf079e38fc4df87bf077e00fc00f80031c7d26fa3df43be807d007a71f39be6f7ccef981f301e7ee43dc7be6f3cdfc7be6f7bdef3bde07bc077800f7cd079a00038000), c1419t⟩
theorem c1419tllll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllll.values = true := by
  decide +kernel
theorem c1419tlllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlllr.values = true := by
  decide +kernel
theorem c1419tlll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128616600620) c1419tllll c1419tlllr (by decide +kernel) c1419tllll_closed c1419tlllr_closed
theorem c1419tllrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllrl.values = true := by
  decide +kernel
theorem c1419tllrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllrr.values = true := by
  decide +kernel
theorem c1419tllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3431199652924) c1419tllrl c1419tllrr (by decide +kernel) c1419tllrl_closed c1419tllrr_closed
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2677835545660) c1419tlll c1419tllr (by decide +kernel) c1419tlll_closed c1419tllr_closed
theorem c1419tlrll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrll.values = true := by
  decide +kernel
theorem c1419tlrlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrlr.values = true := by
  decide +kernel
theorem c1419tlrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128707551084) c1419tlrll c1419tlrlr (by decide +kernel) c1419tlrll_closed c1419tlrlr_closed
theorem c1419tlrrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrrl.values = true := by
  decide +kernel
theorem c1419tlrrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrrr.values = true := by
  decide +kernel
theorem c1419tlrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4245575186081) c1419tlrrl c1419tlrrr (by decide +kernel) c1419tlrrl_closed c1419tlrrr_closed
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4246663298924) c1419tlrl c1419tlrr (by decide +kernel) c1419tlrl_closed c1419tlrr_closed
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2649726836316) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trlll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlll.values = true := by
  decide +kernel
theorem c1419trllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trllr.values = true := by
  decide +kernel
theorem c1419trll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3915499615993) c1419trlll c1419trllr (by decide +kernel) c1419trlll_closed c1419trllr_closed
theorem c1419trlrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlrl.values = true := by
  decide +kernel
theorem c1419trlrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlrr.values = true := by
  decide +kernel
theorem c1419trlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66438224846) c1419trlrl c1419trlrr (by decide +kernel) c1419trlrl_closed c1419trlrr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 113660802) c1419trll c1419trlr (by decide +kernel) c1419trll_closed c1419trlr_closed
theorem c1419trrll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrll.values = true := by
  decide +kernel
theorem c1419trrlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrlr.values = true := by
  decide +kernel
theorem c1419trrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128136820706) c1419trrll c1419trrlr (by decide +kernel) c1419trrll_closed c1419trrlr_closed
theorem c1419trrrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrrl.values = true := by
  decide +kernel
theorem c1419trrrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrrr.values = true := by
  decide +kernel
theorem c1419trrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045704703423) c1419trrrl c1419trrrr (by decide +kernel) c1419trrrl_closed c1419trrrr_closed
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1232233486306) c1419trrl c1419trrr (by decide +kernel) c1419trrl_closed c1419trrr_closed
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028625192914) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128122132917) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 21822815237
noncomputable def c1420tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ac000372c01e200010330d8800040c8eb0000dcb1b140000180000000006030e400001803c500000603587000040c
noncomputable def c1420tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d98d75d5c9b6235d75700798d75d5c8b6635d75700788d75d5c6c7401af150f3d006bc546cf401af1522d88d75d5c
noncomputable def c1420tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038577220692) c1420tlll c1420tllr
noncomputable def c1420tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30d880035a101e2000d6862d880035a19b62000d684003aeb78950000000ca040002eb7281000e000e25758700035a1
noncomputable def c1420tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36aeb79c53c5abade715b16aeb79c53cdabade715b36aeb78ad3c5abade2b5b16aeb78ad3cdabade2b4003aeb79c5
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3678236850349) c1420tlrl c1420tlrr
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3356933709148) c1420tll c1420tlr
noncomputable def c1420trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3d2eb75e1d61abade734f1d2eb75e16c74badd784f36aeb79cd000ebade734f16aeb79cd6c5abade735b36aeb79cd
noncomputable def c1420trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36806bac63c5a01aeb19b16806bac63cda01aeb1a7ac006b6ba00000194e0800056e53828eb001adae8003806bac6
noncomputable def c1420trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1871849420257) c1420trll c1420trlr
noncomputable def c1420trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd75b9f8b675badbaa6d9d6eb6eac3675badbab0d8d6eb6ea01e35badbaa2d8d6eb6ea9b635badba8079d6eb6ea
noncomputable def c1420trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ac0d75bb79b6635d6edf0d98d75bb78eb035d6edc0798d75bb78b6235d6ede6d88d75bb7c36235d6ede2d98d75bb7
noncomputable def c1420trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32360586167) c1420trrl c1420trrr
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3678237276870) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3678285822405) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2eb71aea01ac0018000), (unpackWindows 22 3 5 0x1b3d1e7a6c7478ea7ac4758c36736ce2d980f3c36336c62d880f1d61dac35b369e6d6c5a78b40038000), c1420t⟩
theorem c1420tlll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlll.values = true := by
  decide +kernel
theorem c1420tllr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tllr.values = true := by
  decide +kernel
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038577220692) c1420tlll c1420tllr (by decide +kernel) c1420tlll_closed c1420tllr_closed
theorem c1420tlrl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlrl.values = true := by
  decide +kernel
theorem c1420tlrr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlrr.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3678236850349) c1420tlrl c1420tlrr (by decide +kernel) c1420tlrl_closed c1420tlrr_closed
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3356933709148) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trll_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trll.values = true := by
  decide +kernel
theorem c1420trlr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trlr.values = true := by
  decide +kernel
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1871849420257) c1420trll c1420trlr (by decide +kernel) c1420trll_closed c1420trlr_closed
theorem c1420trrl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trrl.values = true := by
  decide +kernel
theorem c1420trrr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trrr.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32360586167) c1420trrl c1420trrr (by decide +kernel) c1420trrl_closed c1420trrr_closed
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3678237276870) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3678285822405) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 23102815237
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7880035a1000e000e25736700035a1cb7201aed31b9b000372c01f201aed300000003281b3620001033367000040c01e20001030f14000018000000000602ce400001806c500000600f9b000372c
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b9b0d73ab7000035cea7cf9b0d73ab701f2b9d5b68003806b9c6cd9a01ae71b2dcae756da3e6c01adae800000653820000b9d4e08f968d73cd5cd9a000e2b40038d73cd56e5a35cf355b9b006b6ba
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3081773266337) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ae601ac0018000), (unpackWindows 12 3 5 0xcb7203e5b9b1f36b36203c7367372d3e5b9b340038000), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3081773266337) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 1294815277
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0ce3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c7032
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 2574815277
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd00c4c3100c3c30f0300f1
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc80cec33b3f203cb0f20fc8ff2
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 3854815277
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cec338ff20fcb3f2ffc803233f7cfd03c4030f030c31c3c7032
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 7694815277
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f0dc11b0ef40010de0fcd00043780003c370dd000000000600077800040c47d60003b02e8fc370dd0
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x47e6086da840006e1bb9d01de086da84000000328147e600011d1e8380002819a0e0000a040038003795
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3198613390444) c1425tll c1425tlr
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x47e8086e0de68c000081701e8086e0dee8fc36da4e05d0086ff09174021bfc27a30000205ff340005c1e00000194e08ef40005c1e3bd00000e0ae8f80105ed05d1b86eff51746e1bbfdfcd00000e08003c36da3e
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3199616539053) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x21b86e000400018000), (unpackWindows 11 3 5 0x1747ee8b801747e603bd17402e8fcd077a00038000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3198613390444) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3199616539053) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 8974815277
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c4c3df0f703130c7c0c00c3c3000c40f1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce003cff2ffc80cef3c83f203cb0f233cb3f2
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 10254815277
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cec338ff20fcb3f2ffc803233f7cfd03c4030f030c31c3c7032
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14094815277
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7c0c00c0c303030c31
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc80cec33b3f2f3f70320fc8ff2
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15374815277
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0ce3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c7032
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 16654815277
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f7032f0c40f100c3c0c30c70f1
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0cecfc8ff2ffcb0ce
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
