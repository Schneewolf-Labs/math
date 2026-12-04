import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3739M : Machine 4 := unpackMachine4 10302711457
noncomputable def c3739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0cc83fdfff43f2f0f4ffc03c4ff000c0cf033f3cfd
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  decide +kernel
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 14142711457
noncomputable def c3740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3740t⟩
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  decide +kernel
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 16702711457
noncomputable def c3741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3741t⟩
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 1) c3741t.values = true := by
  decide +kernel
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 20542711457
noncomputable def c3742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffc3f2f3f7ffd33f80f10fc4cfc00c03f03ff3c3d
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3742t⟩
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  decide +kernel
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 21822711457
noncomputable def c3743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83fffff43f233f83f1f0f4ffc00c0cfc03c7cfd
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3743t⟩
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  decide +kernel
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 23102711457
noncomputable def c3744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fffffd0fc8cfe03c7c3d00c0cfc3ff3cfd
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3744t⟩
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  decide +kernel
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 1323519457
noncomputable def c3745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdf0f4cfdc3c4c3103c4c3d33f00fcc3f003c00c3c30c0f3cfc
noncomputable def c3745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc3f8c3e03f8ff20fcb3f2ffc80cf
noncomputable def c3745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3745tl c3745tr
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3745t⟩
theorem c3745tl_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745tl.values = true := by
  decide +kernel
theorem c3745tr_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745tr.values = true := by
  decide +kernel
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3745tl c3745tr (by decide +kernel) c3745tl_closed c3745tr_closed
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 1336319457
noncomputable def c3746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66d80016770ec600ab9c463180016770fb600059dc01d800026918c600009c4000000006000038003794000ebcd5e536c600009c4
noncomputable def c3746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec980002813ef602adf919bd80ab7e4def602adf918cd80ab7e401d855e677007d80ab7e43b3602adf936cd80ab7e4
noncomputable def c3746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828426496476) c3746tlll c3746tllr
noncomputable def c3746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c98005bad3ede0016eb59b78005baddede0016eb58c980008950000000ca040002f3528101de00012376c98000895
noncomputable def c3746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec980ab8e566d802af2c77b600abcb101de55e6f576c600abcb101d802af2c4ec600abcb1631802af2c4fb600abcb1
noncomputable def c3746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940227761) c3746tlrl c3746tlrr
noncomputable def c3746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703357186689) c3746tll c3746tlr
noncomputable def c3746trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xded855e76cb6c61579db23ed855e76c99b61579db201d855e76c8ec61579db200019a94e080001579a9e000e55e76c98c61579db2
noncomputable def c3746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c600055cedef655e76c807600055ce3b180015738fbd9579db23b3655e76c98cd9579db2db3655e76c99bd9579db2
noncomputable def c3746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33711168946) c3746trll c3746trlr
noncomputable def c3746trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3af3763f3ef602dd8fd9bd80b763fdef602dd8fd8cd80b763f000e00258fc07d80b763f3b3602dd8ff6cd80b763f
noncomputable def c3746trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c600b764f01d855c593cec600b764f631802dd93d9b6001164f6318004593f6c6001164f3ed8004593f7b6001164f
noncomputable def c3746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015222965839) c3746trrl c3746trrr
noncomputable def c3746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764001985998) c3746trl c3746trr
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xabcaf35015600140018000), (unpackWindows 16 3 5 0xdef6cdecfbded9b6336766c07def6c66d87db36c6318c3b1803b00038000), c3746t⟩
theorem c3746tlll_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tlll.values = true := by
  decide +kernel
theorem c3746tllr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tllr.values = true := by
  decide +kernel
theorem c3746tll_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828426496476) c3746tlll c3746tllr (by decide +kernel) c3746tlll_closed c3746tllr_closed
theorem c3746tlrl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tlrl.values = true := by
  decide +kernel
theorem c3746tlrr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tlrr.values = true := by
  decide +kernel
theorem c3746tlr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940227761) c3746tlrl c3746tlrr (by decide +kernel) c3746tlrl_closed c3746tlrr_closed
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703357186689) c3746tll c3746tlr (by decide +kernel) c3746tll_closed c3746tlr_closed
theorem c3746trll_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trll.values = true := by
  decide +kernel
theorem c3746trlr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trlr.values = true := by
  decide +kernel
theorem c3746trl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33711168946) c3746trll c3746trlr (by decide +kernel) c3746trll_closed c3746trlr_closed
theorem c3746trrl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trrl.values = true := by
  decide +kernel
theorem c3746trrr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trrr.values = true := by
  decide +kernel
theorem c3746trr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015222965839) c3746trrl c3746trrr (by decide +kernel) c3746trrl_closed c3746trrr_closed
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764001985998) c3746trl c3746trr (by decide +kernel) c3746trl_closed c3746trr_closed
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 2689919457
noncomputable def c3747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2330f03d00c0cfc03c7c3d
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3747t⟩
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  decide +kernel
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 3137919457
noncomputable def c3748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8cc30c3f03d00c0cfc03c7c3d
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3748t⟩
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  decide +kernel
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 3329919457
noncomputable def c3749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f233cf03d00c0cfc03c7c3d
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3749t⟩
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  decide +kernel
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 3585919457
noncomputable def c3750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc0f7c3d03f4ffc03c4cfc00c03f00ff03f1
noncomputable def c3750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccffff43f20ff73fd3ff4cf3
noncomputable def c3750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3750tl c3750tr
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750tl_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tl.values = true := by
  decide +kernel
theorem c3750tr_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tr.values = true := by
  decide +kernel
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3750tl c3750tr (by decide +kernel) c3750tl_closed c3750tr_closed
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 3649919457
noncomputable def c3751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc0f7c3dc3f40f100c0cfc3ff03f1
noncomputable def c3751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf3cff7ffd0fc83f3
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3751t⟩
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tl.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tr.values = true := by
  decide +kernel
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 3777919457
noncomputable def c3752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fdc3f40f100c0cfc3ff303d
noncomputable def c3752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf3cff7ffd0fc83f3
noncomputable def c3752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3752tl c3752tr
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3752t⟩
theorem c3752tl_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752tl.values = true := by
  decide +kernel
theorem c3752tr_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752tr.values = true := by
  decide +kernel
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3752tl c3752tr (by decide +kernel) c3752tl_closed c3752tr_closed
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 3883519457
noncomputable def c3753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f233f7cfd30c80f1c3c4cfc00c3c30f3f3c3d
noncomputable def c3753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0fec3fb03e3fcbff230f8ccf
noncomputable def c3753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3753tl c3753tr
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3753t⟩
theorem c3753tl_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753tl.values = true := by
  decide +kernel
theorem c3753tr_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753tr.values = true := by
  decide +kernel
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3753tl c3753tr (by decide +kernel) c3753tl_closed c3753tr_closed
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 3896319457
noncomputable def c3754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f43f13fc40f100c0cfc3ff0cf1
noncomputable def c3754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3fe333f0fefff43f2c0f83fe
noncomputable def c3754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3754tl c3754tr
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3754t⟩
theorem c3754tl_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754tl.values = true := by
  decide +kernel
theorem c3754tr_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754tr.values = true := by
  decide +kernel
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3754tl c3754tr (by decide +kernel) c3754tl_closed c3754tr_closed
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 5185919457
noncomputable def c3755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000cff2ffcb00f0fcb0f1f0f7cfc00c0cfc03c73f2
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3755t⟩
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 1) c3755t.values = true := by
  decide +kernel
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 5377919457
noncomputable def c3756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000cff2ffcb00f0fcb0f1f0f7cfc00c0cfc03c73f2
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3756t⟩
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756t.values = true := by
  decide +kernel
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 5697919457
noncomputable def c3757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0cfcf3f3c3d
noncomputable def c3757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333c00fc00cc03f00f00f
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3757t⟩
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tl.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tr.values = true := by
  decide +kernel
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 5825919457
noncomputable def c3758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c3758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3758t⟩
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tl.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tr.values = true := by
  decide +kernel
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 5953919457
noncomputable def c3759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f233f7cfd30c80f1c3c4cfc00c3c30f3f3c3d
noncomputable def c3759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00fffc8033c03cccf
noncomputable def c3759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3759tl c3759tr
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3759t⟩
theorem c3759tl_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759tl.values = true := by
  decide +kernel
theorem c3759tr_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759tr.values = true := by
  decide +kernel
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3759tl c3759tr (by decide +kernel) c3759tl_closed c3759tr_closed
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 6017919457
noncomputable def c3760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc33ffc8033f0cf3f2f0f43f203c403033f3cfcc3c4ff2
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3760t⟩
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  decide +kernel
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 6209919457
noncomputable def c3761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccff2ffcb00f0fcb0f1f0f7cfc00c0cfc03c73f2
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3761t⟩
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  decide +kernel
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 6337919457
noncomputable def c3762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fcbff20fcbcfdfff73f2c3c7ffc03c7cfc00c0cfc3ff3c3d
noncomputable def c3762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f3c3cc3f33fcc0cf
noncomputable def c3762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3762tl c3762tr
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3762t⟩
theorem c3762tl_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tl.values = true := by
  decide +kernel
theorem c3762tr_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tr.values = true := by
  decide +kernel
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3762tl c3762tr (by decide +kernel) c3762tl_closed c3762tr_closed
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 7685119457
noncomputable def c3763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0f380cffcf7c3d3cf43f233c4cfc03c433c00c033003f0c3d
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3763t⟩
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  decide +kernel
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 7694719457
noncomputable def c3764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccffcf43f20f380f133c433c00c033033f3c3d
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3764t⟩
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  decide +kernel
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 7701119457
noncomputable def c3765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3ce333fffdfcf7cfd0fc8ff103c4cf133f00300cc033c3ff3c3d
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3765t⟩
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  decide +kernel
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 7717119457
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f43f20ff80f100c033c33f0cf1
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 7720319457
noncomputable def c3767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf13fc4cfc00c03300cf0ffc
noncomputable def c3767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0ff8ccf0f3fffd33f7cfd3ff43f2
noncomputable def c3767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3767tl c3767tr
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3767t⟩
theorem c3767tl_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tl.values = true := by
  decide +kernel
theorem c3767tr_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tr.values = true := by
  decide +kernel
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3767tl c3767tr (by decide +kernel) c3767tl_closed c3767tr_closed
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 7723519457
noncomputable def c3768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c3768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf13fc7ff1fcc40f13ff3ffcf0c4cf1
noncomputable def c3768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3768tll c3768tlr
noncomputable def c3768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf20fcbff2fff7c3233f7cfd3ff7f32
noncomputable def c3768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffe33fbcfe0ff8ccf
noncomputable def c3768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3768trl c3768trr
noncomputable def c3768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3768tl c3768tr
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3768t⟩
theorem c3768tll_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tll.values = true := by
  decide +kernel
theorem c3768tlr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tlr.values = true := by
  decide +kernel
theorem c3768tl_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3768tll c3768tlr (by decide +kernel) c3768tll_closed c3768tlr_closed
theorem c3768trl_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768trl.values = true := by
  decide +kernel
theorem c3768trr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768trr.values = true := by
  decide +kernel
theorem c3768tr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3768trl c3768trr (by decide +kernel) c3768trl_closed c3768trr_closed
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3768tl c3768tr (by decide +kernel) c3768tl_closed c3768tr_closed
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 7726719457
noncomputable def c3769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f43f20ff80f100c033c33f0cf1
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3769t⟩
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  decide +kernel
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 7733119457
noncomputable def c3770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3fe333fffdf0f7cfd0fc83f103c4cf133f00300fc033c3ff0ff1
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3770t⟩
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  decide +kernel
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 7736319457
noncomputable def c3771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0ff8ccffff7c3df3f43f20fc40f133c4cfc00c033c3ff0ff1
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3771t⟩
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  decide +kernel
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 7739519457
noncomputable def c3772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcbcfdfff43fe3fc40f133c4cfc00c033c3ff3c3d
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3772t⟩
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  decide +kernel
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 9089919457
noncomputable def c3773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3d0fc80c300f7c3d00c0cfc03c433d
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3773t⟩
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  decide +kernel
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 9345919457
noncomputable def c3774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3d0fc80c303c7c3d00c033033f033d
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3774t⟩
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  decide +kernel
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 9473919457
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d03c7c3d0cf4cfc00c0cf03fc0ffc
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333c3f20ff7ffd0cc80c3
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 9537919457
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333c3f2000c303f0f433d00c0cfc03c7f3d
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 9857919457
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf0fc80f3303fc3d0cf40f100c0cfc00f7f3d
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 9985919457
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccffff7f3df3f43f2f0f40f10fc4cfc00c03f03ff033d
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 10049919457
noncomputable def c3779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcbcfdfff40f30cf43f1f0f4ffc00c0cfc03c7f3d
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3779t⟩
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  decide +kernel
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 10113919457
noncomputable def c3780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf43f203cfc3d00c0cfc03c433d
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  decide +kernel
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 10177919457
noncomputable def c3781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfffd0fc83f3fcf7c3d0cf4ffc00c0cfc03c7cfd
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3781t⟩
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  decide +kernel
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 10245119457
noncomputable def c3782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcbcfdfff430e0fc4ffc03c43f000c00f033f3c3d
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  decide +kernel
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 10248319457
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc830e03c403033f3c3d
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 10261119457
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f20c3bc3d00c0cfc03c7f3d
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 10283519457
noncomputable def c3785tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c3f3f0fcfc0c7f03c000c3f0303c0f030fc
noncomputable def c3785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f23c3cbf0f200fcbf032fc0f4f0fdfc3f430f2
noncomputable def c3785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3785tll c3785tlr
noncomputable def c3785trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3efccf80f3e0fcf8333efcfcbf03e00cf8f33e
noncomputable def c3785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c3785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c3785trl c3785trr
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3785t⟩
theorem c3785tll_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785tll.values = true := by
  decide +kernel
theorem c3785tlr_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785tlr.values = true := by
  decide +kernel
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3785tll c3785tlr (by decide +kernel) c3785tll_closed c3785tlr_closed
theorem c3785trl_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785trl.values = true := by
  decide +kernel
theorem c3785trr_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785trr.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c3785trl c3785trr (by decide +kernel) c3785trl_closed c3785trr_closed
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 2) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 10293119457
noncomputable def c3786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcbcfdfff433ef0f40f10fc4cfc00c00f03ff3f3d
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3786t⟩
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  decide +kernel
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 10296319457
noncomputable def c3787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f20cfbc3d00c0cfc03c7f3d
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3787t⟩
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  decide +kernel
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 10299519457
noncomputable def c3788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f7f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c3788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3fe3ff8ccf0fc833ef3f7ffd03c8cfe
noncomputable def c3788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3788tl c3788tr
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3788t⟩
theorem c3788tl_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tl.values = true := by
  decide +kernel
theorem c3788tr_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tr.values = true := by
  decide +kernel
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3788tl c3788tr (by decide +kernel) c3788tl_closed c3788tr_closed
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 11585919457
noncomputable def c3789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2000c30f03c7c3d00c033033f3f3d
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3789t⟩
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  decide +kernel
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 11777919457
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf0c0c0c3003ff3d0fc80f100c0cfcf0f4003
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 11905919457
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80030c3fc3d00c0cfc03c7f3d
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 12033919457
noncomputable def c3792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4ffc03c7c3d33c0ff000c0c303cc0cfc
noncomputable def c3792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccf0cc83f20ff7ffd00c8003
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3792t⟩
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tl.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tr.values = true := by
  decide +kernel
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 12097919457
noncomputable def c3793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80030c3fc3d00c0cfc03c7f3d
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3793t⟩
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  decide +kernel
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 12225919457
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c03303f43f20fcc0f1f0f4f3000c0c3033f3f3d
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 12353919457
noncomputable def c3795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfc3f3f030fc3cfc0fff03c3f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c3795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd0f3f7ff3dfccf4ff3d0c3f4fc3dff0f4f03d3fff000f1fc0f4f33d
noncomputable def c3795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3795tll c3795tlr
noncomputable def c3795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030cc33f20fcc803f20ffc830320f0c83ffd0cff7f3fdffff43332
noncomputable def c3795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33c03cf3cf3c30cf3c33c330f0303c030f0fc3c3ccf
noncomputable def c3795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c3795trl c3795trr
noncomputable def c3795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c3795tl c3795tr
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3795t⟩
theorem c3795tll_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tll.values = true := by
  decide +kernel
theorem c3795tlr_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tlr.values = true := by
  decide +kernel
theorem c3795tl_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3795tll c3795tlr (by decide +kernel) c3795tll_closed c3795tlr_closed
theorem c3795trl_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795trl.values = true := by
  decide +kernel
theorem c3795trr_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795trr.values = true := by
  decide +kernel
theorem c3795tr_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c3795trl c3795trr (by decide +kernel) c3795trl_closed c3795trr_closed
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 2) c3795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c3795tl c3795tr (by decide +kernel) c3795tl_closed c3795tr_closed
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 12417919457
noncomputable def c3796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc33f0f7f3d00c0cfc03c43f2
noncomputable def c3796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3c3ff0f333fc0ff3cc00f303c30f
noncomputable def c3796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3796tl c3796tr
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3796t⟩
theorem c3796tl_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796tl.values = true := by
  decide +kernel
theorem c3796tr_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796tr.values = true := by
  decide +kernel
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3796tl c3796tr (by decide +kernel) c3796tl_closed c3796tr_closed
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 12545919457
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0fcbcfdfff4033f0f40f10fc4cfc00c00f03ff3f3d
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 12609919457
noncomputable def c3798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80330c3fc3d00c0cfc03c7f3d
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3798t⟩
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  decide +kernel
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 12737919457
noncomputable def c3799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf03cc3f200cc3f3f3f7c3dfcf4ffc00c0cfc03c7ffd
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3799t⟩
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  decide +kernel
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 14101119457
noncomputable def c3800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf1f0c4ffcfff3f3133f0f3cfcf3c3c00c03300cf3cfc
noncomputable def c3800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffff383ce3f38cff333bffd0fcbf3dffc7c3df3f7cce
noncomputable def c3800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3800tl c3800tr
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3800t⟩
theorem c3800tl_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tl.values = true := by
  decide +kernel
theorem c3800tr_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tr.values = true := by
  decide +kernel
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3800tl c3800tr (by decide +kernel) c3800tl_closed c3800tr_closed
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 14110719457
noncomputable def c3801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f0f0fcfc3f0f03c000c0f0f0fc3c3f03c
noncomputable def c3801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff4f0fdfc3f4f03dfcff3f031003c7f03d
noncomputable def c3801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3801tll c3801tlr
noncomputable def c3801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf33ffccfff0cefcff403f23c338333f
noncomputable def c3801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c3801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c3801trl c3801trr
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3801t⟩
theorem c3801tll_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tll.values = true := by
  decide +kernel
theorem c3801tlr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tlr.values = true := by
  decide +kernel
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3801tll c3801tlr (by decide +kernel) c3801tll_closed c3801tlr_closed
theorem c3801trl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801trl.values = true := by
  decide +kernel
theorem c3801trr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801trr.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c3801trl c3801trr (by decide +kernel) c3801trl_closed c3801trr_closed
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 14123519457
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 14126719457
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 14133119457
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3c33f0ffc
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef3f43f233f8cff
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 14136319457
noncomputable def c3805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdfc0f4f0fd003c7f3fcfc0c4f03d0cff0f0fcfc3f3f03c000c0f03c0c3f0f3fc
noncomputable def c3805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff0fe0c3fc03f23cff7f3fd3c3fbf0ff
noncomputable def c3805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3805tl c3805tr
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3805t⟩
theorem c3805tl_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805tl.values = true := by
  decide +kernel
theorem c3805tr_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805tr.values = true := by
  decide +kernel
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3805tl c3805tr (by decide +kernel) c3805tl_closed c3805tr_closed
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 14142719457
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 15361919457
noncomputable def c3807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfc8cff03c403033f3c3d
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3807t⟩
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  decide +kernel
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 16661119457
noncomputable def c3808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c7f3103c7cf13ff0f3c33f0c3c00c03300cf3c31
noncomputable def c3808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfcef3383ceff3bc0efc3bffdfcf7cfd0fc8cce
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3808t⟩
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  decide +kernel
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 16670719457
noncomputable def c3809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3233f7cfd33cbc3103c7c3c00c3c3033f3c3d
noncomputable def c3809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cfcc3f333bccef0fff3f
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3809t⟩
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  decide +kernel
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 16677119457
noncomputable def c3810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4cfc00c3c30f0f3c31
noncomputable def c3810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3810tl c3810tr
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3810t⟩
theorem c3810tl_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tl.values = true := by
  decide +kernel
theorem c3810tr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tr.values = true := by
  decide +kernel
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3810tl c3810tr (by decide +kernel) c3810tl_closed c3810tr_closed
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 16683519457
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c3033f3c3d
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 16693119457
noncomputable def c3812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  decide +kernel
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 16702719457
noncomputable def c3813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c403033f3c3d
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  decide +kernel
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 18177919457
noncomputable def c3814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff003ffc8003f00f3f2f0f43f203c403033f3cfcc3c4ff2
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3814t⟩
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  decide +kernel
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 18369919457
noncomputable def c3815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d0fc80f100c0cfc30f7c03
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3815t⟩
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  decide +kernel
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 18497919457
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff0f43f200c0cfc03c7c03
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 18625919457
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f7c3d33f4cfc00c3c3003c43f2
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 18753919457
noncomputable def c3818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffc3233f7cfd03c4030f0c0cfcf0f43f2
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3818t⟩
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  decide +kernel
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 18817919457
noncomputable def c3819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffc3d00c0cfc03c43f2
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3819t⟩
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  decide +kernel
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 18945919457
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff03c7c3d00c0cfcf3f03f2
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 19009919457
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc8cfdf3f40f100c0cfcf0f7c33
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 19137919457
noncomputable def c3822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffc3d00c0cfc03c43f2
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3822t⟩
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  decide +kernel
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 20481919457
noncomputable def c3823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffdf3f4ffd0fcbc3d03c43f10ff00300fc0cfc3ff0cfd
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3823t⟩
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  decide +kernel
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 21825919457
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f7c3d0ff0ffc00c00fc33f00f1
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f20ff4ffdfff43c3
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 21889919457
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f20ff7ffd0f0fc3d03f4ffc00c0cfc03c7cfd
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 22017919457
noncomputable def c3826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f0fffd0fc80fff3f43f1f0f4ffc00c0cfc03c43fd
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  decide +kernel
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 22145919457
noncomputable def c3827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc83fdfff43c3fcf40f1f0f4cfc00c03303ff3cfd
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  decide +kernel
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 22273919457
noncomputable def c3828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff0cc83fdfff43f2f0f4ffc03c4ff000c0cf033f3cfd
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  decide +kernel
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 22337919457
noncomputable def c3829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000fffd0fc8303f3f7c3dfcf4ffc00c0cfc03c43fd
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  decide +kernel
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 22465919457
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 22529919457
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f23ff7ffd0fcfcfdf0f4cfd03c403033f0ffc0fc43fd
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 22657919457
noncomputable def c3832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  decide +kernel
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 22785919457
noncomputable def c3833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc83fdfff43f3f0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  decide +kernel
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 22849919457
noncomputable def c3834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f20ff7ffd0fcc3f1f0f4ffc00c0cfc03c7cfd
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  decide +kernel
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 22913919457
noncomputable def c3835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3835t⟩
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  decide +kernel
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 22977919457
noncomputable def c3836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3836t⟩
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  decide +kernel
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 23061119457
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f3f7ffd0f380f1f0f4cfc00c03303ff3f3d
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 23083519457
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f7ffd3ff00f100c3c3033f3c3d
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ff8cff
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 23093119457
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f2f3f7ffd0ff80f10fc4cfc00c03f03ff3c3d
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 23096319457
noncomputable def c3840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20ff83f1f0f4ffc00c0cfc03c7cfd
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  decide +kernel
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 24385919457
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3df0f43fc00c00fc33f0ffc
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c33ff7ffd0fc80ff
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 24449919457
noncomputable def c3842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fffd0fc8cfff3f7c3d03f4ffc00c0cfc03c43fd
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  decide +kernel
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 24577919457
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fc83c333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 24705919457
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fffd0fc8cfffcf40f1f0f4cfc00c03303ff3cfd
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 24833919457
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f2fff43320f0fcfd03c7c3d33f003033c0ff03ff03fd
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 24897919457
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0c0c3f2000c3c3f3f7c3dfcf4ffc00c0cfc03c7ffd
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 25025919457
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 25089919457
noncomputable def c3848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd0fc8cfff3f7c3d33f4ffc00c0cfc03c4ffd
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  decide +kernel
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 25217919457
noncomputable def c3849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3849t⟩
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  decide +kernel
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 25345919457
noncomputable def c3850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfffd0fc8cfff0f40f10fc4cfc00c03f03ff3cfd
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  decide +kernel
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 25409919457
noncomputable def c3851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3fff43f233fc3f1f0f4ffc00c0cfc03c7cfd
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  decide +kernel
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 25473919457
noncomputable def c3852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  decide +kernel
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 25537919457
noncomputable def c3853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  decide +kernel
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 4967477
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f38c0ecfc8ff2ffcbc0e
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 1288199477
noncomputable def c3855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2f0383f2f0c8cf2f3cb3f2
noncomputable def c3855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3855tl c3855tr
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3855t⟩
theorem c3855tl_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tl.values = true := by
  decide +kernel
theorem c3855tr_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tr.values = true := by
  decide +kernel
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3855tl c3855tr (by decide +kernel) c3855tl_closed c3855tr_closed
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 2568199477
noncomputable def c3856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334031c0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c3856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec03f3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c3856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3856tl c3856tr
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3856t⟩
theorem c3856tl_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tl.values = true := by
  decide +kernel
theorem c3856tr_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856tr.values = true := by
  decide +kernel
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3856tl c3856tr (by decide +kernel) c3856tl_closed c3856tr_closed
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 3848199477
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10334cfcf3f3c3000c0c30f0f3031
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cff2ffcbc0ef3c83f200cbc3233cb3f2
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 7688199477
noncomputable def c3858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33703103c7c3c00c0c30f0c0cfc
noncomputable def c3858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc0e003fcf2f337c3233c83f2
noncomputable def c3858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3858tl c3858tr
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3858t⟩
theorem c3858tl_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tl.values = true := by
  decide +kernel
theorem c3858tr_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tr.values = true := by
  decide +kernel
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3858tl c3858tr (by decide +kernel) c3858tl_closed c3858tr_closed
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 10248199477
noncomputable def c3859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0fcbc0e33c8c32f0cbcf2333703103c7c3c00c3c3033f3ccd
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3859t⟩
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  decide +kernel
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 14088199477
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33703103c70f1f0f0cfc00c0c30f0c3cfc
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcff2ffcbc0ef3c83f2f337c3233cb3f2
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 16648199477
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2f0383f2f0c8cf2f3cb3f2
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 20488199477
noncomputable def c3862tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x2cb2d5580073a184b552117510002d55800738084b552000182cb2d5480006212cb552001ce2e12d5481d17402cb54c000072cb551140001e12d54450745d000011140000000000c01d447000003000001c0003445000072cb2d530
noncomputable def c3862tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d102155b2145d440003587400002cb5561d00000000314047448861855781d1200000140400002cb545011d120086155e074482cb855781d12212e155e07448000855780001cb2d545b0000784b5516c1d12002e155e074482e185578
noncomputable def c3862tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1997909710168) c3862tlll c3862tllr
noncomputable def c3862tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x744886185e2d1d120086178b474482e185e2d1d120b2e178b4744800085e2d1d12002e178b4744884b85e2d1d120b84b78b4744884b2de2d1d120084b78b4744800b2de2d0074618556c8474480002de2d1d120b2cb78b474488612de2d
noncomputable def c3862tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xb55b1c0801d10000080e0000000c51c0801d12cb5567545d4400001c0800002d51470200738b85549b4001884b5526d00738085549b400002cb55b611d17402d5311400072cb54c4500060b2d549b401ce8615526d
noncomputable def c3862tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32291248953) c3862tlrl c3862tlrr
noncomputable def c3862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1997932944161) c3862tll c3862tlr
noncomputable def c3862trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1121e0212e12f44878b2cb84bd121e84b2e12f44878000b84bdd45600000b0f44878000084bd121e00b2e12f00744b84b215801d184b2c85600744084b215801d100b2c856007440005748800078556ce4600744b2cb215801d18612c856
noncomputable def c3862trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x6122cb2cb571d15802cb2d5c01cc2cb2cb570184802cb2d5d174c0002cb570073002cb2d5c001600b2cb5744878b86184bd121e84b8612f44878086184bd121e00b8612f4487a184b84bd121e0008612f44878b2e184bd121e8618612f
noncomputable def c3862trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301395808018735) c3862trll c3862trlr
noncomputable def c3862trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x739286184b571ce4808612d5c73922e184b571ce48b2e12d5c739200084b571ce4802e12d5c739284b84b5701848b84b2d5c745684b2cb5701848084b2d5c061284b2cb571d158b2cb2d5c01cc84b2cb570005a12cb2d5c06128612cb57
noncomputable def c3862trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44878b861861d121e861861874487a12e1861d121e00b8618744878b2e1861d121e021861874487a184b861d121e0212e18744878b84b861d121e2cb2e18744878000b861d121e00b2e1874487a12cb861d121e00086187
noncomputable def c3862trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301395035038087) c3862trrl c3862trrr
noncomputable def c3862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95239195479) c3862trl c3862trr
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 760666142) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x218612e184086184b84b2e100b84002186154b8550215612d52cb56184b2e12c084b84b2cb2cb00b2c000b0000c0000), (unpackWindows 8 3 6 0x1d174001845d4401d10073874480001c0000), c3862t⟩
theorem c3862tlll_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tlll.values = true := by
  decide +kernel
theorem c3862tllr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tllr.values = true := by
  decide +kernel
theorem c3862tll_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1997909710168) c3862tlll c3862tllr (by decide +kernel) c3862tlll_closed c3862tllr_closed
theorem c3862tlrl_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tlrl.values = true := by
  decide +kernel
theorem c3862tlrr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tlrr.values = true := by
  decide +kernel
theorem c3862tlr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32291248953) c3862tlrl c3862tlrr (by decide +kernel) c3862tlrl_closed c3862tlrr_closed
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1997932944161) c3862tll c3862tlr (by decide +kernel) c3862tll_closed c3862tlr_closed
theorem c3862trll_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trll.values = true := by
  decide +kernel
theorem c3862trlr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trlr.values = true := by
  decide +kernel
theorem c3862trl_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301395808018735) c3862trll c3862trlr (by decide +kernel) c3862trll_closed c3862trlr_closed
theorem c3862trrl_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trrl.values = true := by
  decide +kernel
theorem c3862trrr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trrr.values = true := by
  decide +kernel
theorem c3862trr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301395035038087) c3862trrl c3862trrr (by decide +kernel) c3862trrl_closed c3862trrr_closed
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95239195479) c3862trl c3862trr (by decide +kernel) c3862trl_closed c3862trr_closed
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 2) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 760666142) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 21768199477
noncomputable def c3863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0334cf1f3c70cd03c7cfcc0c7c3c00c3c3033f30f1
noncomputable def c3863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcfce0f3b3ceff38ff2ffc83f233cbcf2cfcbc0e
noncomputable def c3863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3863tl c3863tr
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3863t⟩
theorem c3863tl_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tl.values = true := by
  decide +kernel
theorem c3863tr_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tr.values = true := by
  decide +kernel
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3863tl c3863tr (by decide +kernel) c3863tl_closed c3863tr_closed
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 23048199477
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b03ff3cbc3233c83f2333703103c7c3c00c3c3033f3ccd
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 2568239477
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03830f3c3cff233cbcf20fcbff2
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 3848239477
noncomputable def c3866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3203c70f13334cfcf3f0c3c00c3c30f0f3031
noncomputable def c3866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03830fcc3f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3866t⟩
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tl.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tr.values = true := by
  decide +kernel
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 10248239477
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323c337f0cdf0cc4033130cc400f10c3f0f33cfccf3f03c000c3f0300ccf3c031
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30fff0383c0e3f038330f3c03bfcf200fc83cf2fc3c80cf23f3c80c0e
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 2) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 16648239477
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfc3f233cbcf2f03bccd03c4ccd33f0030f0c3c3cc0c7c32
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 20488239477
noncomputable def c3869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd303c7c0f1f00c4fcfcff3f000f1033f0f0fcfc3f3f03c000c3f0300c3f03cfc
noncomputable def c3869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33f3cc3bf00e0cc3bf30efcfc833f23cfcbf0f2fc0c8f0f200fc8f00e
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3869t⟩
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tl.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tr.values = true := by
  decide +kernel
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 1288279477
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3c70f133c40fdc0c4cfcf3f3c3000c3030f0f00f1
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3f383cecf3bfceffcb3f23fcbcf2f0c8cf20fcbc0e
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 2568279477
noncomputable def c3871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3871t⟩
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  decide +kernel
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 3848279477
noncomputable def c3872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4cfcf3f3c3000c0c30f0f3031
noncomputable def c3872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cff2ffcbc0ef3c83f2c0cbc3233cb3f2
noncomputable def c3872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3872tl c3872tr
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3872t⟩
theorem c3872tl_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tl.values = true := by
  decide +kernel
theorem c3872tr_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tr.values = true := by
  decide +kernel
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3872tl c3872tr (by decide +kernel) c3872tl_closed c3872tr_closed
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 7688279477
noncomputable def c3873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0fcbc0e33cbcfdf0cbcf203c4cfcc0c4c3c00c3c30f0f0cfd
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  decide +kernel
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 10248279477
noncomputable def c3874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f303bc0ef3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3874t⟩
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  decide +kernel
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 14088279477
noncomputable def c3875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc3ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  decide +kernel
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 16648279477
noncomputable def c3876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc3ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3876t⟩
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  decide +kernel
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 20488279477
noncomputable def c3877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0fcbc0e33cbcfdf0cbcf203c7cfcc0c7c3c00c3c3033f0cfd
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3877t⟩
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  decide +kernel
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 21768279477
noncomputable def c3878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc3ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3878t⟩
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  decide +kernel
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 1288319477
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc0c40f1c3c70fc33f3c3c00c3c3003f3cfc
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff0383cfcf3cff2ffc83f233cbcf2cfc8c0e
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 7688319477
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3f7f0fc0c3f0f0fcf00c43f3c3fcf3f03c000c3f03003cf3ff3c
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c03bf00e0cf3c33f23cfcbf0f2fc0c8f0f200fcbf3f2
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 14088319477
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f703103c4cfc00c3c30f0f3cfc
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f2f0c8cf2f3cbc0e
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 15368319477
noncomputable def c3882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc3f233cbcf2f03bcfd03c4cfd33f0030f0c3c3cc0c7c32
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3882t⟩
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  decide +kernel
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 2571399477
noncomputable def c3883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10334cfcf3f3c3000c0c3030f0031
noncomputable def c3883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cff2ffcbc0ec3c83f2c0cbc3203cb3f2
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3883t⟩
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tl.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tr.values = true := by
  decide +kernel
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 15371399477
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f103370cdf3f0c3100c0c3033f00f1
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0380cec33bff20fcb3f23fc800e
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 75439477
noncomputable def c3885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccfc0cfcf3f30f000c0c3003c03f0
noncomputable def c3885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ffc40cdc3373f103c70f10fc4ff1
noncomputable def c3885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3885tll c3885tlr
noncomputable def c3885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec03bc0e033bff20fcb3f23fc800e
noncomputable def c3885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ffce0f3b3ce3f38303
noncomputable def c3885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3885trl c3885trr
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3885t⟩
theorem c3885tll_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tll.values = true := by
  decide +kernel
theorem c3885tlr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tlr.values = true := by
  decide +kernel
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3885tll c3885tlr (by decide +kernel) c3885tll_closed c3885tlr_closed
theorem c3885trl_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885trl.values = true := by
  decide +kernel
theorem c3885trr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885trr.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3885trl c3885trr (by decide +kernel) c3885trl_closed c3885trr_closed
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 139439477
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40cdc337cfc00c0c3033f00f1
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0ecfc8ff2ffc8303
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 523439477
noncomputable def c3887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76007196d00011966474000665991d0000000ca040038e32cd8000f18cb360ef5000391d053638c6320ecd80038c8053601c6320003800379400000000601ea38000180000f2ccb28014dc6318c8
noncomputable def c3887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4632b5301de01cacac0038e32b33002918cb7680760072dda002838cb7680004b324030001195a878000465638201de00014380000065382002918c65b4ef5000038200019920e080038e5663e
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699237741) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1996632ccb328c6438c803946311c6201c40018000), (unpackWindows 6 3 5 0xa00ef01d877a80038000), c3887t⟩
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tl.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tr.values = true := by
  decide +kernel
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699237741) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 779439477
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f200c80cdc33703233c40f1c3c4cfc00c0c30f3f3cf1
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3333f3bfcecccf0ce0f3bc0effc800e033b3ce
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
