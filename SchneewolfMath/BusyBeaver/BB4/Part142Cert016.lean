import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c813M : Machine 4 := unpackMachine4 729539437
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30403dfc07c013c040c10004c3c3cf3f3000c3c30f3c0c01
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f03800e3038f0e00c8ffdfff4cfdf0f7f3df3f4332
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 732739437
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3dfc040c1f304c3c3cf3f3000c3c30f3c3c01
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e03ccc0ef038f0e00c8332f3f4ffdfff400e
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 758339437
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc04cfcfcf00fcf3f0c3cf0f3f3000c3c30f3c0f3c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df307c3d33f7ffd
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 761539437
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc040c1f304c3c3cf3f3000c3c30f3c3c01
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f330fbc3e3cf8ffdfff4cfdfcf40fdf3f4332
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 764739437
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0307cc1ff07c01f3f0ffcfff3f01
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc8c3ef0fbffd33f7cfd3ff4332
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 732747437
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cf00c133f7cf000c3c30fcc0c3c
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff0ef33bc0e0cc800e3038f0e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 764747437
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ffbcfe0ffbffefcf83f2f0fbffdf3f4ffd0cc8cfe
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 707171437
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccffdfff43320304cfd0ff0ffcfff3cfd
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 707179437
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80f30ff43c133f4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 710387437
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf3303c3c0f0333c3c3c3f0f0000c0f030fc0c0303c
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4c3fc0030700c1cc3f003fcc03f0c0fc0c3f303fc
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ce0cf38c33200f3b03ce3cff403323c3f433fdccff70332
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf0cf3333cc3cf30ff3b3fce03f3b0fce33f380cf3
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 716787437
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0fce003cc00ce00cc8000e00f3833fd0030430fd0c0f000303c0c0f0f00ccf00032
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 726387437
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380f33ff40c133f433230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 729587437
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc83ce3ff40c133f40323cf3ff030f3f3000c3c30f3c0301
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 732787437
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce03ccffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 742387437
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe03cc3320ff8ffef3f4ffdfff00c133f7ffd
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 745587437
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe03ccffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 758387437
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc83fe33f40c10f04ffd30f03f0ffc3f3000c3c30f3c0f3c
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 761587437
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80f33ff43c133f43323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 764787437
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ff8ffefffbffd0ccbcfd0304cfd3ff43f2
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 8387195437
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3cf3ff40c133f433230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 9667195437
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cc80f33ff40c133f40323cf3ff030f3f3000c3c30f3c0301
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10947195437
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30f3cffd0304cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 21187195437
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cc80f333f40c10f04ffd30f03f0ffc3f3000c3c30f3c0f3c
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 22467195437
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3ff3ff43c133f43323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 710243457
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc073f030f0f3c03c30f000c3030ccc03f0
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e0c38f0e3f07fc13307cc10f04332
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1993443457
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc043013007c01cc04f3c0004c3c00c003c0cf3001
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c30e0038c0e3c38c320ccbcc1c304cc100c8f32
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 4553443457
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc07f01000700100c0c3c3cf3c01
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e3c380f33cc800e00c8c320cc8c0e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 8393443457
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f007301fc04f3c00c033030f3001
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf32f304c320cc8c0e
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 9673443457
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c07301fc0700100c0c3c3cf3c01
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cc332f30403230c8f32
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 10953443457
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf32f304c320cc8c0e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14793443457
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32f304c320cc8c0e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 17353443457
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32f304c320cc8c0e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 21193443457
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307301fc040c13cf300100c03f030f3c01
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e3c380f330c83320f073c1ff04f32
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 22473443457
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f0103070c1c007c0100c0c3c3cf3301
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e03cc332cf07fc130c8f32
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 716651457
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d00304f0c1fc304f0fc000c3c0300ccf3f0fc
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3033cc33f33cfccf30e303cbc0f20cc3bf30e
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 716699457
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0df307f01030400d0007f3cf3f3c3c00c0c3c3cf3c01
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff0e03cfcf3f03b0f2303833200cb032ccc8f0e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 716779457
noncomputable def c849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf007cfcfff0f3c00c0c3cf0f3f3c
noncomputable def c849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7fc10307cc10f07c3d
noncomputable def c849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c849tll c849tlr
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33c3bf0e33ccc0ec3cb3f20cc8ffdfff7032cccbc0e
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tll_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tll.values = true := by
  decide +kernel
theorem c849tlr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tlr.values = true := by
  decide +kernel
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c849tll c849tlr (by decide +kernel) c849tll_closed c849tlr_closed
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 719851457
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33c0c004333ccccf0f33c000f3003c000c03030cc0c3303c
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8c0cdf03340332fc30400cd0030700c13c30700cd
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf330e3cc3bf30e0c03b300ef0cc8000ec0038330e
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf3303cfc0f3033cfccf3
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 719859457
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c004f33cfccf00001cc0f0333c000c330300c0f3333c
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc80032c00c80332c0034c0cdc0304f0c1fc307c0cd
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c851tll c851tlr
noncomputable def c851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cff30e300cc00f30cc3b330ef0cc8300ecc038f30e
noncomputable def c851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3f03cc0cf3c33cfccf3
noncomputable def c851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c851trl c851trr
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851trl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trl.values = true := by
  decide +kernel
theorem c851trr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851trr.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c851trl c851trr (by decide +kernel) c851trl_closed c851trr_closed
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 719867457
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x304f33cfccf0f001cc0f0333c000c03030cc0c3333c
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332f03340332c0ccb00cd3c307f0c100334c0cd
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccf30efcc380033cc038330e0003b000e0c03b330e
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3f03cc0cf3c33cfccf3
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 719891457
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3040cc1cccf0f001003073330cc0f00330000c330300ccc0333c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3ccc38c033303cc300ecc038cccd303340ccd00cc8330e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 719947457
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccc033303cc330e0c03b300eccc38c0fd00304f0c10ccf00030cc0c3303c3c0040332
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 719971457
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf33ff0cc0f0333cccfc00ff0000c330300cfc03ff0
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c13c304f3c10fff33ffccc3f033fcccff0f001
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038fffd00cc80f323cff40ffd3c0f4c0fd3c3f4cffd
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303cc0cf330fcf3f0e0cc3b330e0fc38c033
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 726243457
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e0cc80c1f30400e3c04c01f004c3c00c003c3cf3f01
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 729451457
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc332f30400d303bc01fc04c3c00c03303cf00c1
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 729459457
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00cbcc10034332fc07c010c04f3c00c0c3c00040c1
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 729467457
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3320034032303bf010304f3c00c0c3cf007cc1
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 729491457
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30034332303bf010304f3c00c0c3cf007cc1
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 729499457
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f30cc800d00c8c0e0307c01fc04f3c00c0c3c0007cc1
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 729507457
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3320034032303bf010304f3c00c0c3cf007cc1
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 729515457
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cf007f0133c0ff000c0c303cc0c3c
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e00cc3330f34332ff0400d0334c0e
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 729531457
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f7cc100f4332fc04f3cf004f3000c0c3030f00c1
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 729539457
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c013c0400100c0c3c3cf0c01
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c38332f30403d00c800e
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 729571457
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00f43c1ff043320307c01fc04c3c00c00f03cf3cc1
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 729579457
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f300f4332303bf010304f3c00c0c3cf007cc1
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 729587457
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfc040c1f304cfc00c0c3c3cf3c01
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c38cce03cc0f20cf7f3d0cc8c0e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 729595457
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f300f4332303bf010304f3c00c0c3cf007cc1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 732643457
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc00e00c8332303bf010304f3c00c0c3cf007cc1
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 2015843457
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0ef3043323c3bc01fc04c3c00c03303cf00c1
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 3295843457
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380f30ccbcc100c8c0efc07c010c04f3c00c0c3c00040c1
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 4575843457
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e00c83323c3bf010304f3c00c0c3cf007cc1
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 8415843457
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 9695843457
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc00f30380320cc8f0e0307c01fc04f3c00c0c3c0007cc1
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 10975843457
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e00c83323c3bf010304f3c00c0c3cf007cc1
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 17375843457
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ef307f010304f3c00c0c3cf004c32
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 21215843457
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380f30cc83c1ff04c0e0307c01fc04c3c00c00f03cf3cc1
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 22495843457
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 25055843457
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cc8c0e3c3bf010304f3c00c0c3cf007cc1
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 742251457
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300fccccf0f33cfccf0f0f0fc3c030f0000c0c030cc3c0333c
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd0c037300d00f3730c13c30700c1f03f000c10c307f0c1
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfbc33ef0cc8033ec0cf80332c0cc8f3cd0cf3733cdfcf34c332
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3cccf8f33efccf8ccf3
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 742259457
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0040001c0004f33c0ccf3333cfccf0f03c0c0f3303c3c3c000303c0c3f030fc3c3f03c
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dfc30400c1c0304f0c1c0037c0cd
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c882tll c882tlr
noncomputable def c882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfb333e3ccfbf03ecc0f8f03e0ccfbc332c0cc8c332f00c80032c00c8c03200cc8303e
noncomputable def c882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3fc3cf30f33c3cfc0f3c03ccc0f30c3cc0cf3
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 742291457
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc0433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f30cc8c3e0cf8ccd0f34fc13307cc1ff04fcd
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 742299457
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04f3c0007c01f3c3ff000c3c30fcc0c3c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33230f8f3e3334fcdf307fc10c34032
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 742307457
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc07ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e0f34fcdf307fc13334332
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 742347457
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304f3cfcf3c01f3c0c3c00c3c30fcc3c3c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe03cfc3e3cfbf3efff433233f7cfd3ff4c3e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 742371457
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0130f0f3c0ff3cf000c3c30fcc3ff0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8cfd0307cc1ff04ffd
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 742379457
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cf007f01f3c3ff000c3c30fcc0c3c
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf83fd0f07fc133f4ffd
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 742387457
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307ffc33f3cfc3ff3c01
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbffd0ccbcfdf0f7f3d33f4ffd
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfe3cfbf3e33f83fe
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 745443457
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cfcc10cc8c3ef007f0100c0c3c3cf00c1
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 4588643457
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f0103070c13cf3f3c00c0c3cf0f3c01
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32f0c8332cccbf32
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303fb0fe03ccf3ef0f833eccfbf3e
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 8428643457
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc1f0cbcc10304cc13f04f3cf004c3c00c03300cf3f01
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3cf80f3333fff230fbcf2fcc8cf23fc833e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 10988643457
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332fccbcc1ff07c32f007f0100c0c3c3cf00c1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cf30f833ef3c8ff2ffc8f3e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 17388643457
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbcc1f0c8332f007f0100c0c3c3cf00c1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffcfbcfe30fbc3e3cf80f3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 23788643457
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffc8332ff07c32fccbf010304f3c00c0c3cf007cc1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80f3f3ffcfe0ffbf3ef0f8f3e33f8ffe
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 751851457
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc33400c1cc007f0013c307c03cfc0f3f030000c0f030300f0333c
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc0cf3cccfb3033fc0ccf03efc0f8c03efc3340332f00f8333e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 751859457
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400c13c307c00d0ccf30001000c3f030fc0f3f001
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fc0ccf0f3fc3cff03ef00c803323c0f8333e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 751867457
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400c13c30430cdfc0f0333c000c0f030fc0c3f001
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033cf333ecc0cff0333c0fbf03e00cc8c03ef00f8333e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 751891457
noncomputable def c899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc13307cc13f07f01f3f3ffcf0040c1
noncomputable def c899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c899tll c899tlr
noncomputable def c899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc8c3ef0f8fcdfc34ccdf337fcd
noncomputable def c899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfbc33fccccf3
noncomputable def c899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c899trl c899trr
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tll_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tll.values = true := by
  decide +kernel
theorem c899tlr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tlr.values = true := by
  decide +kernel
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c899tll c899tlr (by decide +kernel) c899tll_closed c899tlr_closed
theorem c899trl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trl.values = true := by
  decide +kernel
theorem c899trr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trr.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c899trl c899trr (by decide +kernel) c899trl_closed c899trr_closed
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 751899457
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df307fc10037f01fff0001f0040c1
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f37fcd00c8ccd0c34f0dfc37ccd
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc33f0f8f3efcfbf33
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 751907457
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cc1ff07f01f3f3ffcf0040c1
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbfcd3337ccd3f34332
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfbc33fccccf3
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 751947457
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff0333c3cff03e00cc8f03e0ccf8f0fd00304f0c10ccf00030fc0c3f03cfc007f0fd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 751971457
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04ffc33f3cfc0ff3ffc
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff4cfdff07c3dfcf7cfd
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc33f0f8f3efcfbf33
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 751979457
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07cc10f07f01f3f3ffcf0040c1
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c904tll c904tlr
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc0f3f3cfc333cfbf3efcccc3efff43320ff7f3d33f7cfd3ff7c3e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 758251457
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13cf00fcf0070f0cfc333000c303003c0c3c
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc33230f833eff04c0df3043c13f04f0d
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 758267457
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307c01fc07cc133f3f3c03f3c3c00c0c3c3cf3cfc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf3f0fb0f230f8332fc37032ccc8f3e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 758291457
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04c01f004f0130f0f3c00c00f000f00fc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e30f8f3e3034f0df3043c1ff04332
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 758299457
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc040fc00c0c3c3cf0001
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80320034c0d3c34332
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 758307457
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3c00c00f030f00fc
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8332ff04c0d3c3403e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 758331457
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3f00fc33f3c013cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f3f0f833230f8f3e3ff4cfdf3f4f3d30f7c3dfcf7ffd
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 758339457
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0307c01fc04f3c00c0c3c03f3cc1
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 758371457
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0307c01fc04f3c00c0c3c03f3cc1
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 758379457
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c0c3c3cf3c01
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80fdff04c3d3cf4332
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 758387457
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3c00c03f030f00fc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e03f8332ff04c3d3cf4c3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 761451457
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c0433c00c003c30f0f3c
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf83323307cc1033403e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 761459457
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304301fc0400100c0c3c3cf3c01
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8032003430d0334332
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 761467457
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f330f833200f833ef307f010304f3c00c0c3cf0040cd
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 761491457
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc332f3040cd30fbc01fc04c3c00c03303cf00c1
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 761499457
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc80cd00c8c3e0304301fc04f3c00c0c3cf007cc1
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 761507457
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f3033433230fbf010304f3c00c0c3cf007cc1
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 761515457
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04c3c00c0cf03fc0f3c
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e0ccc332ff040cd0f34c3e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 761531457
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 761539457
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d03f4c3ef307f010304f3c00c0c3cf004c3d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 761547457
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 761571457
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e03f43c1ff043320307c01fc04c3c00c03f03cf3cc1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 761579457
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30ccbfc103f4c3ef307f010304f3c00c0c3cf0043c1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 761587457
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d0307cc1ff04ffcf004f3c00c0c3c33f3f01
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0cc83f2f3f43fdfff4c3e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 764659457
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x3540ca793493634d43d961003610547800d029000003100493400ca1124d29350f5e95b8e15c8650d88570d95b8e15c3650d085700000003000090c4347002533cd1c7a50d88572195b8e15c
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0xa4cf260000c41c0800133c70271e8db723658586dc8d51e8db723658636dc8d51e61b7235e71b8de6d85c6e379b5e70361e6d71e003618658400d86185c0d879b5c7986dc8d
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 57205644877) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x51e61b8e5a195b8db8624d61b8e58d95b8db867a50d86e1a194361b867a56e36e1a171b8d77a3546e35de9e71b8d77a79c0d85de80243293360096e34cd8d5034177a85c0d85de8d94361b86
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x258635e57351e8d795cdc7a35e57371e61795cc93635e55351e61795ce58585e5730003c7240e58636e396000107240d47a36e39696161b8e5893636e39671e8db8e5893505e553
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122297967510) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 37015334) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6e38db61b0d88d32930d04cf0ca0c4003000), (unpackWindows 12 2 6 0x8657a536596171e51e85c79c35424d009000), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 57205644877) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122297967510) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 37015334) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 764691457
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fc37ccdff34c3e
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 764699457
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3037cc1fc040c1ff04ffc0004f3c00c0c3c33f3c01
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8f3e03f80320ccbccd3c37f0dff343f2
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 764707457
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fc37ccdff34c3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 764731457
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0307cc1ff07c01f3f0ffcfff3f01
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc8c3ef0fbffd33f7cfd3ff4332
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 764739457
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdf0f7cc1ff07f3dfc04ffcf004f3c00c0c3c33f00c1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbf3e03fbc3e0fc8c3e3cf8cfe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 764747457
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03e00fc80ff23fff4fcfd3cff403323f30400c13c30433fc000c0333c0fff0f0fd
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3ffff80cf30fffbf3fe03ff8fffe0cff8fcfeff3fbf0fefccf8f0fe033f8f3fe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 764771457
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07f010307cc133f0ffc00c0c3c3cf3c01
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f2fcf7cfdfff4c3e
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 764779457
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff07c3d0307cc10f04ffcf004f3c00c0c3c33f3f01
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8f3e03fbffd0cc83fd33f7cfd3ff43f2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 764787457
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d0307cc1ff04ffcf004f3c00c0c3c33f3f01
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe30f8f3efff43320fc80fe
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2047843457
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c0433c00c003c30f0f3c
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03e3307cc10cc8c3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 4607843457
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3ef307f010304f3c00c0c3cf004332
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 8447843457
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3ef3043323cfbc01fc04c3c00c03303cf00c1
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 9727843457
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f80320cc8f3e0304301fc04f3c00c0c3cf007cc1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 11007843457
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 14847843457
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 17407843457
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21247843457
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f30cc83c1ff04c3e0307c01fc04c3c00c03f03cf3cc1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 22527843457
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30fbfc10cc8f3ef307f010304f3c00c0c3cf0043c1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1993443477
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c80c1c3f3001cc070c1
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c380f3c3cfcf23ccbf3233c8c0e
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 2015843477
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf0f033cccf303c00c033000f0c3c
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb0c103f30fc0304c32
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cccf3f3ccf0e33cbcf230380f3
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 2025443477
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f333c3cf3f3c30f3c3c00c003cc0f033c
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccb0c1f007f010307cc1
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33cfbf3e03ccc3efcc8cf2f3cbc3e
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
