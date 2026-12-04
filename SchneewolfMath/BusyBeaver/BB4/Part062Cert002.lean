import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c271M : Machine 4 := unpackMachine4 153077387
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303303b03d30c8c03c3c703103c70cc00000cc00c403d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 5279365387
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380030c0c0f100000cc00c4c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 18079365387
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3c0c03f0c0cc0e300f303c3c703103c70cc00000cc00c4c32
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 165781387
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330f8c0d30c830303c4031c0c40cc0003c00c3330f1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 165797387
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330f8c0d30cb00303c4031c0c40cc0003c00c3330f1
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 165813387
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0cc0d30c8c3e03300310003c0000300f1
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 165821387
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0d30c8c3e00c40f10003c00033000d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 165853387
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f4c3230f80310003c0003300f1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 165877387
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c70cc0003c000330031
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03f0f4c3230f8303
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 165893387
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f4c3230f80310003c0003300f1
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 2728965387
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7031f0c40f13333ccc00000ccc330031
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fcc0cf03f0c8c3e0c0ff03
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 7848965387
noncomputable def c282tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x287749cd10d89dd27348b627749cd28d89dd2734a362001dc50000000b714000000004010d880077148b62001dc500041dd2734
noncomputable def c282tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4362775dcd22d8ddd2734a3637749cd000a5dd273400292749cd00045dd273443632749cd22d8c9d2734a3632749cd10d8ddd2734
noncomputable def c282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1151149876) c282tlll c282tllr
noncomputable def c282tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29775dcd10d8ddd77348b63775dcd28d8ddd77348b63275dcd28d8c9d7734a362775dcd000a1dd77344363275dcd000a49d7734
noncomputable def c282tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8c9d26b98b627749ae68d89dd26b900287749ae68d880076b98b620000a0400000022818b62001dae4004000b6b9
noncomputable def c282tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1157627904641) c282tlrl c282tlrr
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394609776436) c282tll c282tlr
noncomputable def c282trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29275dae400a1dd76b98b63275dae68d8c9d76b900297749ae62d89dd76b900292749ae62d8ddd26b9a3637749ae68d89dd76b9
noncomputable def c282trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x51ae93af29b1680eebca051a03baf29b16ba4ebca000a0001629b16800089ea363775dae400a5dd76b96c4a0000e0808680008ae
noncomputable def c282trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394676885177) c282trll c282trlr
noncomputable def c282trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21a03ba51c146baee8de000005b900c0003a4ea236c5ae93a378146ba4e8de051aebbaf29b1680ee8de051a03ba379b16baee8de
noncomputable def c282trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aeea536c5aebba51c146baee9470000e93a94c146ba4e947051a03ba51c086ba4e9476c5ae93a51c086baee947
noncomputable def c282trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861466646855) c282trrl c282trrr
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861527464906) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2806972753593) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbbaf275ceebddd293a47749d773a4e01dc002c0038000), (unpackWindows 9 3 5 0x14a36316c50d8828d6c5a04340040000), c282t⟩
theorem c282tlll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlll.values = true := by
  decide +kernel
theorem c282tllr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tllr.values = true := by
  decide +kernel
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1151149876) c282tlll c282tllr (by decide +kernel) c282tlll_closed c282tllr_closed
theorem c282tlrl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlrl.values = true := by
  decide +kernel
theorem c282tlrr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlrr.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1157627904641) c282tlrl c282tlrr (by decide +kernel) c282tlrl_closed c282tlrr_closed
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394609776436) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trll.values = true := by
  decide +kernel
theorem c282trlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trlr.values = true := by
  decide +kernel
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394676885177) c282trll c282trlr (by decide +kernel) c282trll_closed c282trlr_closed
theorem c282trrl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trrl.values = true := by
  decide +kernel
theorem c282trrr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trrr.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861466646855) c282trrl c282trrr (by decide +kernel) c282trrl_closed c282trrr_closed
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861527464906) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2806972753593) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 11688965387
noncomputable def c283tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b67b76dd92cd9eddb764b366776dd9000b1ddb7644367b76dd90000000b7144366776dd926d98007714000000004010d98007714b366001dc526d99ddb764
noncomputable def c283tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b66776dae6cd99ddb6b99b66001dae6cd980076b90010002dae50d980002819b660000a06cd9d21b7644367486dd926d9d21b764002d486dd900000002281
noncomputable def c283tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3067983716) c283tlll c283tllr
noncomputable def c283tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb367b75330400b6dd4cc1b366775330400b1dd4cc19b67b753306cd9d21b6b9002d486dae400b6ddb6b99b67b76dae6cd9eddb6b99b67486dae66d99dd4cc1
noncomputable def c283tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6cf30dbb74816cc36edd205b203bb749b3cbb6edd205b2edbb749b36800099e021a00026b9b328000382b367485330400b5214cc1000a0001629b3c80eedd2
noncomputable def c283tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669810896065) c283tlrl c283tlrr
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2984097465) c283tll c283tlr
noncomputable def c283trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x59aea427b9b36c2909ee6cdb0dba7b8166c36e9ee6cdaea427b816680ee9ee6cdaedba7b816cc290dd205b2ea43749b3cc290dd26cda03ba7b8166bb6e9ee
noncomputable def c283trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b67b7520decd9edd4837002c77520dc0046dd48374367b7520dd0d99dd48379b6677520dc0004290b23000005b900c0003a90b23001077520decd99dd4837
noncomputable def c283trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96303909358) c283trll c283trlr
noncomputable def c283trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x59aedba93c086c36ea4f059a03ba93c086bb6ea4f6cdaedba93c00b5214837021a03ba93e6d9d214837001148520dd0d9d214837b36748520ddb3680eea4f
noncomputable def c283trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a90b5b00010a42d6c166c290a4f0000edbad6c000436eb5b059aea4293c086c290a4f059b0dba93c086ba90a4f6cdaea4293db36c290a4f
noncomputable def c283trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870126312015) c283trrl c283trrr
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3067955255) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1871727627730) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x290deddb3bb748536ea1dd48520ea421b73b6e01dc002c0038000), (unpackWindows 9 3 5 0x16b36736cd0d982cd6cda04340040000), c283t⟩
theorem c283tlll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlll.values = true := by
  decide +kernel
theorem c283tllr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tllr.values = true := by
  decide +kernel
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3067983716) c283tlll c283tllr (by decide +kernel) c283tlll_closed c283tllr_closed
theorem c283tlrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrl.values = true := by
  decide +kernel
theorem c283tlrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlrr.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669810896065) c283tlrl c283tlrr (by decide +kernel) c283tlrl_closed c283tlrr_closed
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2984097465) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trll.values = true := by
  decide +kernel
theorem c283trlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trlr.values = true := by
  decide +kernel
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96303909358) c283trll c283trlr (by decide +kernel) c283trll_closed c283trlr_closed
theorem c283trrl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrl.values = true := by
  decide +kernel
theorem c283trrr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trrr.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870126312015) c283trrl c283trrr (by decide +kernel) c283trrl_closed c283trrr_closed
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3067955255) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1871727627730) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 15528965387
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7ccc00000cc3330031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3e30cbc3230f8303
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 20648965387
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dbcdd3734a36e774dcd2edb9dd37340029374dcd0000000b714000000004010d88007714bb62001dc500041dd3734
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa36e774dae4004000b6b90028774dae68db80076b943620000a06ed8800028100000008a06edb80076b9
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220099118900) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b7680eebce6dda000227808680008ae051a03baf39b1280003820029374dae68dbcdd36b9bb6f374dae4002800058a
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ddae9ba77c0003a6ea53051ae9ba77c08680ee9c76ddae9baf38000016e4030000e9ba88db7680ee9c7
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87705447374) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220048787129) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1374cee9ba6e01dc002c0038000), (unpackWindows 10 3 5 0x2edbd1b7002976c50d8b6ed051a04340040000), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220099118900) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87705447374) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220048787129) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 7852165387
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f33c0c000000c30300cc
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8f32fcc83f100c433103c4c32
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3fbc3e3fcbff230f8f3e
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 9132165387
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c8f032030c400f1033c433cc0ff3030cc0000000cc033300031
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c333e0fcf803033cfc8fff20fcc8f0f23f3c8303e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 10412165387
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00000c00333ccc
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323cc80320cc40f10fc4c32
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c288tll c288tlr
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fffef3f8ffe0c0ff3ef0f8f3e00fbcf23fcbff230f8cfe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 20652165387
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbc323cc83f10cc40f130cbfcc0f30fcc333000003000ccf330031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbcfe3ff8303fcfbc3e3cfbff2f3c8ff230f8cfe
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21932165387
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032000c400f1033c433cc0000000cc0c3303fcc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0fcf8030300cfc303e3c3c8f3f23ffc8333e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23212165387
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00003c00333ccc
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8c320cc40f10fc7c32
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c291tll c291tlr
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffef3f8ffe0c0c0fe3cfbf3e30fbcf23fcbff2f0f8cfe
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 175365387
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc3ef00f303c3c703103c70cc00000cc00c4c32
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 5311365387
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030c0c00f03c4c3200000cc00c4c3e
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 18111365387
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c403100000ccc333031
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcf03f00c303cc0ff03
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 2818565387
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c300c40000330c32
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 4104965387
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03c30003c0f030003803030030c303200cc4003200f3000000030000cc000c430f2
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 4140165387
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03c30003c0f03000f803030030c303200cc4003200f3000000030000cc000c430f2
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 4143365387
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3100f3303cc30f3000cc0000000c0c030300cc
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf830f2cc3c8003200cc7033130cc43032
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0330c0c0f03c3c0c0303c000cc0030c00f0303
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033c000f0033f03c30030f00c300f0cc3c3
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 14338581387
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8303030c0310000c00033000d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 15621765387
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c31f0c4ccc00030000333ccc
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fc33f3cfc30330cbc32f0380c3
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 15624965387
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3230c4cf1f3c7ccc00c70cc00000cc3333031
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc03f0cff33ffc0c0c30c0f3033c0f0c3
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 15631365387
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32f03bcf130c4cf130cbccc00c70cc00000cc3333031
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fc33fccfff03030f303c00c3033c0f0c3
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 15637765387
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c0fc32f0380c333c403130c40cc0000c0c3330c32
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15647365387
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc3133c7cf1f33003100000cc3330c31
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff038303030cc3f
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 15656965387
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c7c3133c7ccc00000cc3330031
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c3f0cbc3e0c0c03f
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 15660165387
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4c3133c7ccc00000cc3330031
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c3f0cbc3e0c0c03f
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 15663365387
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32f0fbcf130c4cf130cbccc00c70cc00000cc3333031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c303c00fc03cc0c0c3
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 15669765387
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc303f0cbc3e030cc3133c4ccc00000cc00c4c32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 16898565387
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c0c0c300c40000330c32
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 22021765387
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc400f10c0c43fcc000c433310c330cfc000330c0c000000c00030f0033cc
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc00c30fc380303000fcfff20c038f0f20c0c8f0323cfc8330e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 22024965387
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0cc0e0c0cf03c3c703103c70cc00000cc00c4c32
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 22060165387
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c800f1033c430320cf303fcc0000000cc0c3300031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c3000fc033f0ccf83f3e3cfc8fff20c0f80303
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 22063365387
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c70f130c803100000ccc333031
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0c0c3c30f303c00fc030c0cf03
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 712981387
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c40cc0000cc0f3030cc
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccc320c3730d3c34c0e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 716181387
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf03230c8c0e00c40f10000cc0033030d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 719381387
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f3000cc0000c0033030cc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf3333c34c32c03430dcc34c0e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 741781387
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330031c0c7cc00003c0033000cc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330f8333ccccf0d303430dcc34c32
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 751381387
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13034031c0c40f1f3000cc0003c0033030cc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333fc34c320c3730d3c34c3e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 3266597387
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc320ccc0f303300310000cc0303030d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 713061387
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c703133c40cc0000cc0f3030cc
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc32ccf4f3dfcf7c0e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 716261387
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038333c0c8f3dfcf4c32f3c403133c7cc00000cc0033033d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 732261387
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40320cc4cf13fc40cc0f30cc000000c03f00031
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0cccf0efc3bcce0038c0e3cc8cf23fcbc0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 764261387
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10cf40310cc4cf13f000cc0000cc00f003cc
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffef0f8cfe33c83f23fcbcfe
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 3266677387
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4031c0c433df0300cc0000cc0f3030cc
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fccccf33fcf4c320ccff33
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 22466677387
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc0fd30c833303300310000cc0f03033d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 713101387
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c73310f333cc00c7fc00333cc00000cc03f030cc
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf7ff1c0f433d0fc73f1c3c4cf1f3c4ff1
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff2fff4c323cc83fdcff4cfd03f70fdf3f4ffd
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccffce0ccf333333bccef038f0efc38fce
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 716301387
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0f2ccc8f32cfcb03203c433d03300003300fc000c4c32
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 3266717387
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40cc0f30c0c0000cc03f00f0c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33303cccf20cf4c323cc8ff2
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 8453765387
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3033c0ccc333c000333000003000c30300c
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c313cc7f31ff30031f3333cc3f30c31
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cceff3bff2f03bf0e3ccbf32ffc4c32f0cbcf2
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3ccff3330cfc330ccc00f
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 11013765387
noncomputable def c330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03300c0c3003000003000cc033c0
noncomputable def c330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf10cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c330tll c330tlr
noncomputable def c330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0ef3c8ff2ffc8f32fcc8c32ffc4032f0c8cf2
noncomputable def c330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf33fccc30f30cfc33fc3bcceff38333
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c330t⟩
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tll.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tlr.values = true := by
  decide +kernel
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330trl.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330trr.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21253765387
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333300ccc300cc03030c00003000cc033c0
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3133c7c310cc4f31ff300310f333cc3f30c31
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f038cf2f3c8ff2f0c8f323fc7ff130cbf32
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc333f33bfce30ccf33
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 23813765387
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc333330cc03030c03303c0cf033000003000c30000c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf10cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bf0ef3c8ff2ffcbf3203cbc32ffc4c323cc8cf2
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ccff330cfcc33f0cffce333bcce00cc333
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 776965387
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cbc0ecccf03133c70cc00000cc00c7cf1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 780181387
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f103330cc0000cc0f300031
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc0e0ccf333c0c8c32cc34f0dfc34c0e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 780221387
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0df00c80c0d0c3c43cf10cc34ffc000330fcc000000f0c03cf000031
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0e00cccfc0ef3fc8f00e3cc3bc0f2f33cbc332f30c83c32f3ccbc3f2
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 780253387
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0ccf0323cf7f3d30c803133c7cc00000cc0033033d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 780261387
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038333c0c8f3dfcf4c32f3c403133c7cc00000cc0033033d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 780293387
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400310c3c43cf13ff0000cc00000f0c03cf000ccc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf00e3cc38ff0ef33cbc3f2f00c83032f03cbcff2
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2063365387
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f300ccc330ccc0f033c000000c0c30000c
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c73313cc7f31c0c4c313f33fcc00c4331
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfff2f03bcce33cbcf2ffc4c32f0c8ff2
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f30f3c3ff0ffccf00f0ccf3333ccc30f
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 3343365387
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf130c40f1c3c7ccc00c70cc00000cc3333031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ffccc30fcc3c333cccfc0ef0c8c0ec0ccf33
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11023365387
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x824a0000e0800055d63820012002dae4000000228100016388a04004d8eb6b90012eb55cd000058eb71400136955cd1b048007714000000004000003ac71000000002dc51b048000281
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4aaeb2700016abac9d2d855d691f000075b920d2d81dd691f4b6003bac9c0969dd6ac24b60000120c096bac782e000aeb1d628096800082e025aeb4ab08000016e483
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55d63baceb56d2abad2b55d2ab807758eb0016eb1c0038000), (unpackWindows 5 3 5 0x25b0025ad8240048000), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 12303365387
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d120000a04004f5ef86c00138ebe1b0004c31d86c4b6e03be1b00049def86c00000000401b4480078140000002e050004bdef86c
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25a00028b8004c312de1a24a0000e08002800058a0012f7c3784004f5f0de10012002db052db80f0de1001277c3784004e3b0de1
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf86120c09dbe18eca4b68000120c00001704830277d7bdf0809de3af7c2027603bdf0809d9def7c20276f7bdf0809dc31d7c2
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x969df0c5f00010c4b09c004be18937025a7862f4c00075f0c270001896120d2da00f0c270000f7c309c00063b0c27
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123831427) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1889114552258) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x863af86218963b0ebe0f7c0ef800f0c75fd7bdef79def01de002c0038000), (unpackWindows 6 3 5 0x12dba5b4025ada240048000), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123831427) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1889114552258) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 16143365387
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130cb03130c4cf13333ccc00000ccc330031
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fccccf33f03b0330ccff33
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 17423365387
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73cc3f33fcc3333ccc00000ccc3303cc
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233c8ff130c4cf1f3c7ff1
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f3bfcec0cccceffc8c0ef03bcce
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3ccff33c0ff33f
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 23823365387
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x824a0000e0800055d73820012002dae4000000228100017388a04004dceb6b90012ebd5cd00005ceb714001379d5cd1b048007714000000004000003ae71000000002dc51b048000281
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4eaeba700017abae9d2d855d799f000075b920d2d81dd799f4b6003bae9c0969dd7ac24b60000120c096bae782e000aeb9d628096800082e025aebceb08000016e483
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55d73baeebd6f3abaf3bd5d3ab80775ceb0016eb9c0038000), (unpackWindows 5 3 5 0x25b0025ad8240048000), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 4629765387
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff100c80310cc4cf13c300cc00000c030303cc
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcceff383333fcbc0e0cc8f3233cbf0e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 8469765387
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cbc0e0ccc0310000c0c0330cf1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9749765387
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cbc0e0ccc0310000c0c0330cf1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 11029765387
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf13c300cc00000c030303cc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcceff383333fcbc0e30c8f3233cbf0e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 21269765387
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf13c300cc00000c030303cc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33bfce0ccfc0e3cc8cf23fcbf0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 22549765387
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c3203c4c313cc4cf13f300cc3330c0c000000c3c30031
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f00cfcceff383333c38c0ef03bcf23ccbf32ffcbf0e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 23829765387
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40310cc4cf13c300cc00003c030303cc
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcceff383333fcbc0e3cc80f233cbf0e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 792981387
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f03bc0d30c8333f3c703133c70cc00000cc00c4c0d
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 792989387
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430d0cc4cf13fc40cc0f303c00000cc03f00031
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383333fcbc0ef338cf20fc80f2c0c8c32c3cb3f2
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 793021387
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333034c32f038cf100000cc00c400d
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 793029387
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330c800ef038cf100000cc00c4c0d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 793053387
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f4c32f0380310003c000330cf1
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 793093387
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc32f038cf100000cc00c4c3d
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 793101387
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc403d30f40f100000cc00c4cf1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff0e333bc0e30c8f323038f0e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 793109387
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d33c4ff130f403100000cc0f30331
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333033bcceff3bc0e3cc8cf23fcbf0e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 796165387
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cf13fc40320f3003100000c00330331
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0ef33bfce303bc0e33c8ff20038f0e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 8479365387
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323cc4cf13fc4fcc00c40cc000000c3330c31
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f00cc333303ff0ef33bff2fccbcf2f03bfce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 11039365387
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c3233c43313cc4ff100c43cc3f300cc00000c03330c31
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f00cfcceff38333f03bff2003bcf2fcc8cf23fcbf0e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21279365387
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e0ccccf100000cc00c4c32
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 23839365387
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0380ce0ccccf100000cc00c4c32
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 805781387
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc3ef034c320ccfcf1c0c4cf1c330000f0000cc00c4c0d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 805821387
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cccc0df034c3200c4cf10003c00033000d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 805853387
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3d30cbc3e00c4cf10003c000330c3d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 3368965387
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c7ccc00c70cc00000cc3333031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff330c3f30f0ccf333f0c8c3ef0f8f33
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 8488965387
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4800b6c100130b2db0400000022814b670a3e1912d9800028100010b08a0400042cb814001278520d12d980078140000000040000052161000000002e050004be14834
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25a03c293c096d1f0a4f000005c120c000597048300010a42c9c096d2169ae6cf27851f08002d21658a6cca0000e08002800058a025a00026b9b3cbe147c2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295405092057) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14859f0a1e14852147c0078428f8596002c0038000), (unpackWindows 4 3 5 0x4b6604b40048000), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295405092057) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 12328965387
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001628004c2d2de16d4a0000e08004f5f0de10012002db04004bdf0de100136ec37852da800028100136ebe1b0004c2dd86c0012f7be1b000000001004b6a001e050000000b8140013d7be1b00000002281
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9680f0b5700010b4b09c0049e169370001d7c309c0005a584830000f7c309c0005bb0c270000f86120c09d9e16eca000005c120c09ddbaf7c20276f7bdf0809df5ef7c202770b75f080007618483
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40399538862) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x42dd3c2d0b4add875f07be003c2dd7f5ef7bde002c0038000), (unpackWindows 4 3 5 0x4b6a04b40048000), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40399538862) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16168965387
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0f8c32f0c833333c4031f0c4ccc00000ccf333cf1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8492165387
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8ff130c8f3100c4c3133c4fcc3333cccf0300000030c0c0333fcc
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c333003fc0ffffbf3ef3fbff2fccbcf2f0f8033
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 11052165387
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c3233c40310cc4ff13f33ccc0f300cc00000c03333fcc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbf3ef3f833330fbff200fbcf2fcc8cf23fcbc3e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21292165387
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233c40310cc4ff13f33ccc0f300cc00000c03333fcc
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc333f3fbffe0cffff2f0fbcf2fcc8cf23fcbf3e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 23852165387
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbc323cc8ff10cc4cf130cbfcc0f30fcc33300000f000ccf330031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe33fbcfe0ccff3ef0f8f3effc8cf2f3c8ff230f80fe
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
