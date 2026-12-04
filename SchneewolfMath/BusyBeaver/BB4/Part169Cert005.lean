import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c280M : Machine 4 := unpackMachine4 1098637217
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0ccf302c308c0e03c40cd00c0c303cc3002
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1162637217
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccf0c2cc080c230380f1033433000c0c303cc3002
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1226637217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c3b3c23038333cc080cdc008f3000c0c3003c70c2
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1162653297
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0b0c203c40fdc008c0c0c3033000c0c303cc0f0c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f33038f0e0f0b3c23f0b033
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 7690653397
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00230380f100c0c3030300fd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 10250653397
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000b00230380f100c0c3030300fd
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15370653397
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002f008c0e30c40f100c0c3030300fd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 23050653397
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e030b002cc0b0c203c4c0c3c3033000c0c303cc00fd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 7690653597
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cfc30b002cc08c0e03c4c3c3cf033000c0c303cc00fd
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 10250653597
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cfc308302cc08c0e03f4f3c03c4f3000c0c3030f3002
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 20490653597
noncomputable def c290tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab114c6ac2eab8012aa8c32e004aaa30cbc931aa82aaf24c6aa2eabc931aa82aae004aaa30cbc531aa82aaf14c6aa2eabc531aa8000a001aaa00000000180000064c46000004531180000b14c6aa0002c931aa8
noncomputable def c290tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea7c5314d4001f14c5350aa7c5314d4ba9e64c535000799314d42a9e64c53530c799314d4c330004aac0aac0012ab0bab0004aac2eac4931ab0c33114c6ac0aac4931ab0c33124c6ac000780064d4
noncomputable def c290tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207339383472) c290tlll c290tllr
noncomputable def c290tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x158626357dd55d498d5f7597526357dd000098d5e54000262328100000355e5405526357ddc31e0049350aa780124d4ba9e0049352ea7c9314d4001f24c5350aa7c9314d4c31f24c53500000003281
noncomputable def c290tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19860255be165d40956f855860255be101540956f855862635be1661898d6f855750255be155d498d6f8598602557dd015498d6f8597502557dd01540955f7557502557dd56180955f759752635be1
noncomputable def c290tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1753997334493) c290tlrl c290tlrr
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3352160310484) c290tll c290tlr
noncomputable def c290trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab124c589aeac4531626c33114c589b0cc19316262ab064c589aeac19316262ab114c589aeac000662666180002468aac0006626000b24c5438002800050e000a64c5438002c53150e5618000246b0cc0006626
noncomputable def c290trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550249c46561898a71199862629c4655d498a711998600c9c46015498a71199752629c4665d4032711805500c9c4655d4032711aeac0012626c33124c5898aac0012626c330004989958600c9c46
noncomputable def c290trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207343576614) c290trll c290trlr
noncomputable def c290trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eabc931556c32f14c5558aabc9315562aaf14c555aeab9931556c32e64c555aeabc53155666180002529975000094a561800025299860249c4665d409271195860249c4655d40002528aab9931556
noncomputable def c290trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x198602498bf65d409262fd58602498bf015409262fd58626298bf661898a62fd57502498bf55d498a62fc00026298bf015498a62ff0cb80125562aae004955aeab8012556000003262fd97526298bf
noncomputable def c290trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353238246742) c290trrl c290trrr
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474518359110) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12926314c4c9882494c5203240030000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c290t⟩
theorem c290tlll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlll.values = true := by
  decide +kernel
theorem c290tllr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tllr.values = true := by
  decide +kernel
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207339383472) c290tlll c290tllr (by decide +kernel) c290tlll_closed c290tllr_closed
theorem c290tlrl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlrl.values = true := by
  decide +kernel
theorem c290tlrr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlrr.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1753997334493) c290tlrl c290tlrr (by decide +kernel) c290tlrl_closed c290tlrr_closed
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3352160310484) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trll.values = true := by
  decide +kernel
theorem c290trlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trlr.values = true := by
  decide +kernel
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207343576614) c290trll c290trlr (by decide +kernel) c290trll_closed c290trlr_closed
theorem c290trrl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trrl.values = true := by
  decide +kernel
theorem c290trrr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trrr.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353238246742) c290trrl c290trrr (by decide +kernel) c290trrl_closed c290trrr_closed
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474518359110) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23050653597
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0e3c383c2cc0b0c2cf080fd3cf00f13cc003030c033030f3002
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1290661397
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f7c3103c4cf1f0c0c0c00c303030c3c0c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0fc00bc0203f4cfdf3f4c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3850661397
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303800f303f00233f7cfd000bc02
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10250661397
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3033c0c00c0c30f0c3c31
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0ff00800ef3f4002c008c0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 14090661397
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 15370661397
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c7c3103c4c0c00c0c30f0c3c0c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f303803f30ff00203f4cfdf3f7c02
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 21770661397
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 23050661397
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x338303f00038c002fc008300e003f400f10c0f4f00c000c030303c0c40002
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2570661597
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d03c70f100f7c3c30c7c3000c0c3030f3c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc0e033f0cff3f700203f70fd33f7c02
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3850661597
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdf3c70f133c4c3df0c4c3cf0f0c3000c3030f0c00f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf303bc0ec33fc02003800233f7cfdc00b00e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 8970661597
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf4f03dfc0f7f0f10c3c4f0f10c0f7f031fc0f0f031fc0c000300c0c0f0303c0f000f1
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3c03bf0020c03bf00e30008f0fdfc3f400fd3ccf7f33d0c3f7c002
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 10250661597
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc0c3cf0f033000c0c30f0c0f30
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7cf1f0c7f3103c4c3d
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc0bf02030bc0233f7cfdc008302
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0e303bc0e0c3bf0e
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14090661597
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc0233f7cfdc008c0e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15370661597
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc0233f7cfdc008c0e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 16650661597
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0380ff33ffc0233f7cfdc008c0e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 21770661597
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f0f3c3103c7c3000c303030c0c3c
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f4ff1f3c43f1cfc7ff1
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02fff4002c00b3fd33f7cfd0ff4ffd
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffcce303bc0e33380ff
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23050661597
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff0033803ce00038c002fc008300e003f400f10c0f4f03c000c030303c0c40002
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2570677577
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cfcc003cc0f0330ccc0c3000c3030f0c0f30
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f400203f70fd33f70f133c7331fcf303103c7cf1
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef30800ec0380c2c30b30230083023c08cc2
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce303fc0f033b0cecc38f0efc38cce
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 7690677357
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0023008c0e00c40f100c0c3000300fd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 11914677217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038003003c0fd00c0c3003c7002
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 12042677217
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0e000c00f03f400200c0c3003c7002
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 12554677217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f430f100fc400fd3c0c000f0000c0c0300c0c000f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c00330003c300f0c038f00e3000bc0023003830ce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 12682677217
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303cf0ec308c0e00cf30203f70023cc003030c033003c40c2
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 15370677397
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c4c0c00c0c30f0c3c0c
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 15370677537
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c60016cb0000067f67100543fb3cb02ed0fecf2c37b43fb3cb04336005b28000880cfeac000000006000003fb3180000a001b2810c880cfeac
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbbdf679da1def7d9e76841158000a99000bd9e768405df679da10000000ca040007663281da1867f671011580067d464560019f5000000d9895
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723192371652) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c6000663e015067f5938002800040e000afecd0398c60000b1ada180b663b40540000302da180b676c59158000ad92a180b663b62ba8000302
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4322005979ca8600cf676da18033d9d800880065e72ef6fecd19b7bdbfb3466ded067f59399b40000b5a0176fecd1990cd8016466
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804259878478) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723168107953) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfe80167f66033c0030000), (unpackWindows 16 3 5 0xdef65ded0cd80bb432200450c66d0c2a18c8ac115ef682ed002a00028000), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723192371652) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804259878478) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723168107953) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 15370677577
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3c70f133c40fdf0c4c3cf0f0c3000c3030f0c00f1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccce033b0cef33b00e303bc02000b002003bc0e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 16650677597
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc023038c3f03c40fd00c0c3030f3002
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 20490677357
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc40f1003030c00c0c303cc00cc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3038f0e30ff0c2300b3023c08cc2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 24458677217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383c330fc0fd00c0c3003c7002
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 24714677217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0ecf08c0e0f0f30203f70023cc003030c033003c70c2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 24842677217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0ecf08c0e0f0f302c00830203c403030c0f3003f70c2
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 25098677217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ffdc0080fd00c0c3003c4cfd
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 25354677217
noncomputable def c323tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe6b8004abc15abb639aa8e6aed8e6aa15ae0012af056ae004aaa39ab8012aa8000000006000003629180000a001aaa0002b639aa8
noncomputable def c323tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbab51cd5f76ead02557dde7340955f74aad47357dd00000355e540004735795e6b8d8e6bc000000032810001148ca04aad02557dd
noncomputable def c323tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489873640176) c323tlll c323tllr
noncomputable def c323tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd73800024680550000302000a0001438002b62950e2ab51cd6fc6ead4735bf12ab40956fc6ead0255bf1e7340956fc79cd4735bf1
noncomputable def c323tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad00cde46e6b8004b8d95ae3639e36e6b8d8e78db9ae0006e36015526c749805565b1d2656b8001b8d95ae0012e36
noncomputable def c323tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22843956518) c323tlrl c323tlrr
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3972114110429) c323tll c323tlr
noncomputable def c323trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56ae004955b9cd472de46d5d4000252b5ce000094ae7340937918aad472de46e7340337918aad024de46bab4093791aead472de46
noncomputable def c323trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19b1483d73926c759b57565b1d66d73996c759b5ce19b1d6656aed8e555b9abb639556d5d466c759b57549b1d66
noncomputable def c323trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963046929750) c323trll c323trlr
noncomputable def c323trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x569e0049b5eead472d8bfe7351cb62fc00780066d7e73409362fc000472d8bf000003362fcaad024d8bfbab409362fcaad472d8bf
noncomputable def c323trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35ce65b1cebd73926c73ac05565b1cebd5d596c73ac05549b1ceb001ed8e5b5d5a7b6396d7e69ed8e5b5f57549b1ceb
noncomputable def c323trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3961973188311) c323trrl c323trrr
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106632323) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207536107078) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8e400965b1936266c6396824d019ad8a40030000), (unpackWindows 12 3 5 0xd739cd715ae739abab4556b9abab57d5d402a80028000), c323t⟩
theorem c323tlll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlll.values = true := by
  decide +kernel
theorem c323tllr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tllr.values = true := by
  decide +kernel
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489873640176) c323tlll c323tllr (by decide +kernel) c323tlll_closed c323tllr_closed
theorem c323tlrl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlrl.values = true := by
  decide +kernel
theorem c323tlrr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlrr.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22843956518) c323tlrl c323tlrr (by decide +kernel) c323tlrl_closed c323tlrr_closed
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3972114110429) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trll.values = true := by
  decide +kernel
theorem c323trlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trlr.values = true := by
  decide +kernel
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963046929750) c323trll c323trlr (by decide +kernel) c323trll_closed c323trlr_closed
theorem c323trrl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trrl.values = true := by
  decide +kernel
theorem c323trrr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trrr.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3961973188311) c323trrl c323trrr (by decide +kernel) c323trrl_closed c323trrr_closed
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106632323) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207536107078) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 25482677217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc080fdc008f3000c0c300cc00f1
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0e0f0b3c230383f3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 10693217
noncomputable def c325tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b8ae2818862e2b8a09a18b8ae280a89ae2b8a0000a001a280002ae2b8a0000000006000001a2b1800000b8ac600a862e2b8a0
noncomputable def c325tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a18003a282689ba2b8a02a18003a281886000e8a09a18e8ae280a89ba2b8a0000ae8ae280a863a2b8a06218e8ae281889ba2b8a0
noncomputable def c325tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298404000) c325tlll c325tllr
noncomputable def c325tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15007466c405445719b1431115c66c513445719b10001158ca0400000d15956226003a282689800e8a00000000ca040004571595
noncomputable def c325tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800040e4310074573513401d15cd01500000c0913445715cd44d007466c405445715cd431115c573405401d15cd
noncomputable def c325tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152126884273) c325tlrl c325tlrr
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724104702112) c325tll c325tlr
noncomputable def c325trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15007458b8054457162e431115c58b9134457162e015003458b90c400d162e000ab8ad038002ba2b40e43100001c6913400d162e
noncomputable def c325trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26861a2b4469a180019118a861a2b446621868ad118a86000644644d007458b90c4000073a44d00001ce98860006446
noncomputable def c325trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152126883374) c325trll c325trlr
noncomputable def c325trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6218e8ad119889ae2b4469a26b8ad118a863a2b4466218b8ad11a6862e2b446622668ad11a6899a2b4462a18b8ad118a89ae2b446
noncomputable def c325trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2689800e4469a180039118a89800e44662260039118a86000e4462a26e8ad119889ba2b4469a26e8ad119886000e446
noncomputable def c325trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2647371461702) c325trrl c325trrr
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724132082758) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698528782) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d18ae203440073a2b5c5668ac0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c325t⟩
theorem c325tlll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlll.values = true := by
  decide +kernel
theorem c325tllr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tllr.values = true := by
  decide +kernel
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298404000) c325tlll c325tllr (by decide +kernel) c325tlll_closed c325tllr_closed
theorem c325tlrl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlrl.values = true := by
  decide +kernel
theorem c325tlrr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlrr.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152126884273) c325tlrl c325tlrr (by decide +kernel) c325tlrl_closed c325tlrr_closed
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724104702112) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trll.values = true := by
  decide +kernel
theorem c325trlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trlr.values = true := by
  decide +kernel
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152126883374) c325trll c325trlr (by decide +kernel) c325trll_closed c325trlr_closed
theorem c325trrl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trrl.values = true := by
  decide +kernel
theorem c325trrr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trrr.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2647371461702) c325trrl c325trrr (by decide +kernel) c325trrl_closed c325trrr_closed
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724132082758) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698528782) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10709217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383c2cc0b0c2cf080f103f433000c0c303cc3002
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 74717237
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700230380cc00c0c3000300f1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 74717257
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0cc0203f7002303803103c400c00c0c30033003d
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 74717277
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0020038c0e03c40fd00c0c300330002
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 74717337
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f0c2c00b30230380cc03c433000c0c303cc00fd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 74717357
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103300310cc400c00c0c303cc030c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33308c0e3c38f02c008c02cc0b0c2
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 74717377
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f0c20c0b30230380f103f4f3000c0c300333002
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 74717477
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00230380f100c0c3003f00fd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 74717537
noncomputable def c334tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4563b8bc533009562f157c02558bc001003562f18ab8012aa8baae004aaa005c02558bcba98004aaa0aa60012aa86298004aaa00004771da0000000006000001ab1da0000a001aaa0aab8012aa8
noncomputable def c334tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaaf2ac7780002c771de02aaf2ac77818a64ab1de0ba992ac77818abcab1de0000b2ac77814cc6e3b8bc55f1b8ee2f00046e3b8bc533158ee2f157c563b8bc0171b8ee2f0aa64ab1de0
noncomputable def c334tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24786483388) c334tlll c334tllr
noncomputable def c334tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55563bbb153140956ec55750255bb10001b8ede5400000d5795000158ede540550255bb1000158eca06eabc771de00000000ca04aabc771de062991dc7782ea64771de062af1dc77800006e3b281
noncomputable def c334tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55d5b8edf7405500003020155b8edf754c5563b7dd55d558edf754c56e3b7dd55d40955f7405502557dd53140955f754c56e3bbb155d558eeec40556e3bbb155d5b8eeec4055563b7dd
noncomputable def c334tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427361741745) c334tlrl c334tlrr
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731829968352) c334tll c334tlr
noncomputable def c334trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1575000094a55d5b8ed9194c5000094a0155b8ed9194c5563b64655d558ed9194c56e3b64655d409559180550255646531409559194c500d56465314000246805500d564655d40355918055563b646
noncomputable def c334trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aae6ac55b98ab9ab156e62986ac55b80029ab156e2a986ac55baea61ab156e62ae004955aea600125562aae0049558aa600125566298001955aea600065566298004955aeab8012556
noncomputable def c334trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731755078998) c334trll c334trlr
noncomputable def c334trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1aaf40362af1dc55baeabc77156eba991dc55b8aa6477156e62991dc55b8aabc77156ebaaf2ac55b8aabcab156e62af2ac55b98a64ab156e000b2ac55b8aa64ab156eba992ac55b8002c77156e
noncomputable def c334trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62af1dbf0aeeabc76fc2bba991dbf0acaa6476fc2b62991dbf0acaabc76fc2bbaaf2abf0acaabcaafc2b62af2abf0ad8a64aafc2b000b2abf0acaa64aafc2bba992abf0ac002c76fc2b
noncomputable def c334trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74904579) c334trrl c334trrr
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207160599918) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x371dd63b04aa0354009477195626ac40030000), (unpackWindows 11 3 5 0x1755d8ab9557ba98c530aa62aea531402a80028000), c334t⟩
theorem c334tlll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlll.values = true := by
  decide +kernel
theorem c334tllr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tllr.values = true := by
  decide +kernel
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24786483388) c334tlll c334tllr (by decide +kernel) c334tlll_closed c334tllr_closed
theorem c334tlrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrl.values = true := by
  decide +kernel
theorem c334tlrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrr.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427361741745) c334tlrl c334tlrr (by decide +kernel) c334tlrl_closed c334tlrr_closed
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731829968352) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trll.values = true := by
  decide +kernel
theorem c334trlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trlr.values = true := by
  decide +kernel
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731755078998) c334trll c334trlr (by decide +kernel) c334trll_closed c334trlr_closed
theorem c334trrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrl.values = true := by
  decide +kernel
theorem c334trrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrr.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74904579) c334trrl c334trrr (by decide +kernel) c334trrl_closed c334trrr_closed
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207160599918) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 74717577
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c383c2cc0b0c2cf080fd0ff00f13cc003030c033003f3002
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 74717597
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00230380f100c0c3003f00fd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 138717217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3c008c0e03c403030c00fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 202717217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c00e30380ce03f400200c0c3003c7002
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 7946717217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033cc0ecc0b0c23c380f103f433000c0c303cc3002
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 10506717217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033cc0ecc0b0c23c380fdc008f3000c0c3003c4302
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15626717217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc008c0e0f0cc3d00c0c3003c40fd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 16906717217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e0f0c0fd00c0c3003c7002
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 20746717217
noncomputable def c343tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad426fcd8aaab09bf3634aac26fcd8000b09bf362aad00109a8d2b400426a0aaac26fcd8d2aa00426a0aaa80109a8aaaa00426a00003f2fca0000000006000001a6fca0000a001a6a0aad00109a8
noncomputable def c343tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x137e5a5400065f9695000197e4a040000003281000137e4a0400000d3695aab4fcbf3634aabf2fcd82ab4fcbf360aaabf2fcd8d2b509bf360002bf2fcd8aaaafcbf3634ad3f2fcd8
noncomputable def c343tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932727020760) c343tlll c343tllr
noncomputable def c343tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5565f9ae9555537e6ba55a54df9ae95694084eba40550213ae95554084eba40554df9ae9555597e5b555a54df96d5015597e5b540554df96d55554084db555a502136d5555537e5b555a565f96d5
noncomputable def c343tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x569537e74f805565f9d3e015537e74f95550213d3e5694084f4f95554df9d3e5694034f4f805500d3d3e5554034f4f8002800050e569597e6ba40550000302569400020680550213d3e
noncomputable def c343tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466032954089) c343tlrl c343tlrr
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819190485) c343tll c343tlr
noncomputable def c343trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aaa9a6f566000a69bd598aaa9a6f566aab4004153b4aa801054e2ab4004153b4ad001054e2aaa004153aaad000654ed2b400195395a50000842569597e74f955500008422ab4001953aaaa801054e
noncomputable def c343trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaaafcbd59b4aabf2f566000afcbd59aaad426f566d2b509bd598aaabf2f566d2ab09bd598aaac26f566aaab09bd59b4ad1a6f5662ab469bd59aaad1a6f566000b09bd598aad426f566
noncomputable def c343trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3619208754534) c343trll c343trlr
noncomputable def c343trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x34aabf2db2b2aaafcb6caeaaabf2db2bd2b509b6cacaad426db2baab509b6cac002bf2db2baaab09b6cac002c26db2b2aab09b6cac0001a6d403aab4fcbd59b4ad3f2f5660000fcb500f4aac26db2b
noncomputable def c343trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x556d97e5edd5ab65f97b7001197e5edd55b4df97b756ad37e5edc05b65f97b7001137e5edd55b02137b756ac084dedc00400d37b7aab4fcb6caf4ad3f2db2b016c084dedc05b4df97b7
noncomputable def c343trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700348715) c343trrl c343trrr
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700355430) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466032954686) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32fccdf90426034c0083f2f84de69bc0030000), (unpackWindows 11 3 5 0x1a56aaad155ad2ab5554aaaab4a555402a80028000), c343t⟩
theorem c343tlll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlll.values = true := by
  decide +kernel
theorem c343tllr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tllr.values = true := by
  decide +kernel
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932727020760) c343tlll c343tllr (by decide +kernel) c343tlll_closed c343tllr_closed
theorem c343tlrl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlrl.values = true := by
  decide +kernel
theorem c343tlrr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlrr.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466032954089) c343tlrl c343tlrr (by decide +kernel) c343tlrl_closed c343tlrr_closed
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819190485) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trll.values = true := by
  decide +kernel
theorem c343trlr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trlr.values = true := by
  decide +kernel
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3619208754534) c343trll c343trlr (by decide +kernel) c343trll_closed c343trlr_closed
theorem c343trrl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trrl.values = true := by
  decide +kernel
theorem c343trrr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trrr.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700348715) c343trrl c343trrr (by decide +kernel) c343trrl_closed c343trrr_closed
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700355430) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466032954686) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23306717217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcc0e0f0b3c23c3b30203f70023cc003030c033003c70c2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 394717217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3c2cc0b0c230380f103f433000c0c303cc3002
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 458717277
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f103f4f3000c0c300cc030c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f08c0e3c383c2030b0c2330b3c2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 458717297
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c33308fc230380f103f430c00c0c300cc7002
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 458717337
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c3b3c2c308cc23f0b00203c40fd0c3003030c0f300cc7302
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 458717357
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00833103c40fd003030c00c0c303cc0031
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f08c0e3c38cc2cc08f02c30b3c2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 458717377
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f103f430c00c0c303cc0331
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3c2cc0b0c23308fc2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 458717397
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00833103c40fd003030c00c0c303cc0031
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c38003330b3c2cc08f02c308fc2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 458717437
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30383c333083fdc008fc203c433c0cc4cf000c0c303fc00fd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 458717477
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f0023308fc20cc40f100c0c300cf00fd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 458717497
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0833d03f70020cf033100c0c303cc00f1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc0e330b3c23f08f0e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 458717557
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c3b3c2c308cc23f0b00203c40fd0cf003030c0f300cc7302
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 458717577
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f103f4f3000c0c300cc033c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3c2030b0c23308fc2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 458717597
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f103f433c00c0c303cc0331
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0e030cfc2c308cc2cf08c0e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 522717217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3c2cc0b0c230380fdc008f3000c0c3003c4302
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 586717217
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33c3b3c23038003cc080fdc008f3000c0c3003c70c2
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
