import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3497M : Machine 4 := unpackMachine4 3900396677
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f13334ffc00c0c3c33f00f1
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cffefffbcfe0fcbc3e33f83fe
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 5250796677
noncomputable def c3498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30c3c0033337c320c0c0f10034c3c00c0c3000c40cd
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  decide +kernel
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 5506796677
noncomputable def c3499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30fffcbf32f3c80c33f340f13334c3c00c03303cf3c32
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  decide +kernel
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 5634796677
noncomputable def c3500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30fffcbf32f3c80c3f0c8ccd3f34f3c00c0c3c03c4332
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  decide +kernel
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 5826796677
noncomputable def c3501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30ff0c80f303c403030f0ccd
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  decide +kernel
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 5890796677
noncomputable def c3502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ff0c803303cc0f13034c3c00c3c3030c4ccd
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  decide +kernel
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 7682796677
noncomputable def c3503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff20c3fc32fccbcf203c4ccd00c0c3c3cf0fcd
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3503t⟩
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  decide +kernel
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 9090796677
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c40cf10c0f0333c000c033300fcc03f3c
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cfff200c0c030f3c3c8fcf20cf343fcd3c0c8f3f2
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 9346796677
noncomputable def c3505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fff20c0ff323f37c32f3c80cd00c40f130f003030c0f303cf0ccd
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3505t⟩
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  decide +kernel
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 9474796677
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c3c00c0c303cc0f3c
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fff20c0ff323f34032f0cbcf2
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 9730796677
noncomputable def c3507tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c3f0f0ff300c0f0f03c0ccc0f330000c0f0303f0c03f30
noncomputable def c3507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3343cf10303430cd0f0c400f13fcf03031030c430f1
noncomputable def c3507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c3507tll c3507tlr
noncomputable def c3507trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc8fc32ff0c8f3323ff34f0320f334fccd3cf37f032
noncomputable def c3507trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c033300c3c330ffcfcbfff2ffccbf0f2ff3c80033
noncomputable def c3507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c3507trl c3507trr
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3507t⟩
theorem c3507tll_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tll.values = true := by
  decide +kernel
theorem c3507tlr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tlr.values = true := by
  decide +kernel
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c3507tll c3507tlr (by decide +kernel) c3507tll_closed c3507tlr_closed
theorem c3507trl_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507trl.values = true := by
  decide +kernel
theorem c3507trr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507trr.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c3507trl c3507trr (by decide +kernel) c3507trl_closed c3507trr_closed
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 10050796677
noncomputable def c3508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fff20ccff323f37c32f3c80cd00c40f130f003030c0f303cf0ccd
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3508t⟩
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  decide +kernel
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 10242796677
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc830ff0cbf32f3c8ccd3f34f3c00c0c3c03c4032
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 11586796677
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3fcf2f0cbf32ffc80f13334c3c00c03303cf0fcd
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 11714796677
noncomputable def c3511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ff3c8332fccbff200c8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3511t⟩
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  decide +kernel
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 11906796677
noncomputable def c3512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ffccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3512t⟩
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  decide +kernel
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 12034796677
noncomputable def c3513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3fcf2f0cbf32ffc8ccd3f34f3c00c0c3c03c4032
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3513t⟩
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  decide +kernel
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 12290796677
noncomputable def c3514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130f0f3c30c7cf000c3c30fcc3ff0
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fff200cff323334fcdf0cbcf2
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3514t⟩
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tl.values = true := by
  decide +kernel
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 12610796677
noncomputable def c3515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30ffccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3515t⟩
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  decide +kernel
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 14338796677
noncomputable def c3516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f003fcf03203c0c03c3003c430cd000c030f00c0f003cd
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3516t⟩
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516t.values = true := by
  decide +kernel
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 14466796677
noncomputable def c3517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffc8303fcc8fcdf0cbcf23334f3c03c4ff000c0cf030f03cd
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3517t⟩
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  decide +kernel
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 14594796677
noncomputable def c3518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffff20c0ff3200cbc32f3c83cd03c4ccd30f003033c0ff03cf0fcd
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3518t⟩
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  decide +kernel
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 15170796677
noncomputable def c3519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffc8333fcc8fcdf0cbcf23334f3c03c4ff000c0cf030f03cd
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  decide +kernel
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 15298796677
noncomputable def c3520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f13334c3c00c0cf03fc0f3c
noncomputable def c3520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fcfff2f0cbf32f3c8333
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3520t⟩
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tl.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tr.values = true := by
  decide +kernel
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 15362796677
noncomputable def c3521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff337c320cfccf1f3c7c3c00c0c3c03c4ccd
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3521t⟩
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  decide +kernel
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 17026796677
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffc8303f3cbf3233c8ff23f34ccd0f34f3c00c0c3c03c7c32
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 17154796677
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffff20c0fcf2fcc8cf23fc80320f34fcd03c403030f0f3c3337c32
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 17730796677
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffc8333f3cbf3233c8ff23f34ccd0f34f3c00c0c3c03c7c32
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 17858796677
noncomputable def c3525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83cd3f340f100c0c3c3cf0ccd
noncomputable def c3525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fcfff233cbcf23fc8333
noncomputable def c3525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3525tl c3525tr
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3525t⟩
theorem c3525tl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tl.values = true := by
  decide +kernel
theorem c3525tr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tr.values = true := by
  decide +kernel
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3525tl c3525tr (by decide +kernel) c3525tl_closed c3525tr_closed
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 18050796677
noncomputable def c3526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c700d033703100c0c3030f00f1
noncomputable def c3526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff303f0c8c030c0cf03
noncomputable def c3526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3526tl c3526tr
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3526t⟩
theorem c3526tl_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tl.values = true := by
  decide +kernel
theorem c3526tr_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tr.values = true := by
  decide +kernel
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3526tl c3526tr (by decide +kernel) c3526tl_closed c3526tr_closed
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 18306796677
noncomputable def c3527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233343cd3f34f3c00c0c3c0cf00f1
noncomputable def c3527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0fff233cbcf23fc8303
noncomputable def c3527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3527tl c3527tr
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527tl_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tl.values = true := by
  decide +kernel
theorem c3527tr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tr.values = true := by
  decide +kernel
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3527tl c3527tr (by decide +kernel) c3527tl_closed c3527tr_closed
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 18626796677
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cfcccdf337c3c00c0c3c03c7c32
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 18690796677
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 19010796677
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccff3ffcbf32f3c83333f34ccd0f34f3c00c0c3c03c7c32
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 20485996677
noncomputable def c3531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c333c3ccf00c0f3c0f0000c3c030303c00cf0
noncomputable def c3531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c7fcfc003c43cfc3c3f3f0fc033f0fcfc
noncomputable def c3531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3531tll c3531tlr
noncomputable def c3531trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c337f0cd3c0cbf3f100fc433f13cfc430cd
noncomputable def c3531trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfff30efc038330e3cc38033f
noncomputable def c3531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c3531trl c3531trr
noncomputable def c3531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c3531tl c3531tr
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c3531t⟩
theorem c3531tll_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531tll.values = true := by
  decide +kernel
theorem c3531tlr_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531tlr.values = true := by
  decide +kernel
theorem c3531tl_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3531tll c3531tlr (by decide +kernel) c3531tll_closed c3531tlr_closed
theorem c3531trl_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531trl.values = true := by
  decide +kernel
theorem c3531trr_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531trr.values = true := by
  decide +kernel
theorem c3531tr_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c3531trl c3531trr (by decide +kernel) c3531trl_closed c3531trr_closed
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 2) c3531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c3531tl c3531tr (by decide +kernel) c3531tl_closed c3531tr_closed
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 20489196677
noncomputable def c3532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d1e7535330002cd4d48c4d1e0002270002800048c000000006000001d4d180000135346000029d4d48c
noncomputable def c3532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa6cd49400029a3281000a001d4968f4cd4d9d0015275367428f49d4d9d0015335367400000003281
noncomputable def c3532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324944250060) c3532tll c3532tlr
noncomputable def c3532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15203aa8d80548000382a3e20000e09e9a29b37a92a68001dea5e9a00077a92a68a6cdea53478007545
noncomputable def c3532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a68d9a9afde9a00ea6bf2a68d9a9afc000366a6970152d9aa8da8f4b66aa36000003a9a5ca9a00ea6bf
noncomputable def c3532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814412499510) c3532trl c3532trr
noncomputable def c3532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324906919205) c3532tl c3532tr
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa6ce6a69d4d6cd403a80038000), (unpackWindows 7 3 5 0xf4d0a9a268fa3d202a40028000), c3532t⟩
theorem c3532tll_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532tll.values = true := by
  decide +kernel
theorem c3532tlr_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532tlr.values = true := by
  decide +kernel
theorem c3532tl_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324944250060) c3532tll c3532tlr (by decide +kernel) c3532tll_closed c3532tlr_closed
theorem c3532trl_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532trl.values = true := by
  decide +kernel
theorem c3532trr_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532trr.values = true := by
  decide +kernel
theorem c3532tr_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814412499510) c3532trl c3532trr (by decide +kernel) c3532trl_closed c3532trr_closed
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 2) c3532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324906919205) c3532tl c3532tr (by decide +kernel) c3532tl_closed c3532tr_closed
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 20492396677
noncomputable def c3533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3c3f3f0fc033f3f03c000c00cf00c0f030fc
noncomputable def c3533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc433f13cfc7f0f1ff3f000f13c3c403f1
noncomputable def c3533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c3533tll c3533tlr
noncomputable def c3533trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2303cbc0f2333c8f0323c337f0cdf00cbf032
noncomputable def c3533trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfff30efc038330e3cc38033f
noncomputable def c3533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c3533trl c3533trr
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c3533t⟩
theorem c3533tll_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533tll.values = true := by
  decide +kernel
theorem c3533tlr_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533tlr.values = true := by
  decide +kernel
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c3533tll c3533tlr (by decide +kernel) c3533tll_closed c3533tlr_closed
theorem c3533trl_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533trl.values = true := by
  decide +kernel
theorem c3533trr_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533trr.values = true := by
  decide +kernel
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c3533trl c3533trr (by decide +kernel) c3533trl_closed c3533trr_closed
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 2) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 20501996677
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc3bcceff3bff2f0cbf32f3cbc0e
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 20505196677
noncomputable def c3535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d33340f10fc4c0d3cf0cfc00c00f030f0ffc
noncomputable def c3535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcceff3803fffcbc0ef0cbf32f3cbf0e
noncomputable def c3535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3535tl c3535tr
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3535t⟩
theorem c3535tl_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tl.values = true := by
  decide +kernel
theorem c3535tr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tr.values = true := by
  decide +kernel
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3535tl c3535tr (by decide +kernel) c3535tl_closed c3535tr_closed
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 20508396677
noncomputable def c3536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c80f10fc4ccd3cf0cfc00c00f030f0ffc
noncomputable def c3536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0cfcf0efc3bcce0038c0efccbcf2ffcbc0e
noncomputable def c3536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3536tl c3536tr
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3536t⟩
theorem c3536tl_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tl.values = true := by
  decide +kernel
theorem c3536tr_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tr.values = true := by
  decide +kernel
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3536tl c3536tr (by decide +kernel) c3536tl_closed c3536tr_closed
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 20511596677
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37c3203c43f133340fc33f0c3c00c00f03cf0ffc
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3803f30fcf0efc38c0ef3cbff2f03bcce
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 20517996677
noncomputable def c3538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c3538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c3538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3538tll c3538tlr
noncomputable def c3538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3ef3cbff2f0cbccd3f37fcdfccbc3e
noncomputable def c3538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3538tl c3538tr
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3538t⟩
theorem c3538tll_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tll.values = true := by
  decide +kernel
theorem c3538tlr_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tlr.values = true := by
  decide +kernel
theorem c3538tl_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3538tll c3538tlr (by decide +kernel) c3538tll_closed c3538tlr_closed
theorem c3538tr_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tr.values = true := by
  decide +kernel
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3538tl c3538tr (by decide +kernel) c3538tl_closed c3538tr_closed
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 20521196677
noncomputable def c3539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c3539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3539tll c3539tlr
noncomputable def c3539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c3539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c3539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3539trl c3539trr
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3539t⟩
theorem c3539tll_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tll.values = true := by
  decide +kernel
theorem c3539tlr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tlr.values = true := by
  decide +kernel
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3539tll c3539tlr (by decide +kernel) c3539tll_closed c3539tlr_closed
theorem c3539trl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539trl.values = true := by
  decide +kernel
theorem c3539trr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539trr.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3539trl c3539trr (by decide +kernel) c3539trl_closed c3539trr_closed
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 20524396677
noncomputable def c3540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd3f343f13ff00f133340fc33f0c3c00c00f03cf3cfc
noncomputable def c3540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffefcfbcfe0cfcc3ef0fbcf2f0cbf32ffc8f3e
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3540t⟩
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  decide +kernel
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 20533996677
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2f0cbf32f3cbc3e
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 20537196677
noncomputable def c3542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2f0cbf32f3cbc3e
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3542t⟩
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  decide +kernel
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 20540396677
noncomputable def c3543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdf0c80f10fc4ccd3cf0cfc00c00f030f0ffc
noncomputable def c3543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0cffcfe0ff8ffef0fbf3ef3c83f2ffc8cfe
noncomputable def c3543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3543tl c3543tr
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543tl_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tl.values = true := by
  decide +kernel
theorem c3543tr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tr.values = true := by
  decide +kernel
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3543tl c3543tr (by decide +kernel) c3543tl_closed c3543tr_closed
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 20543596677
noncomputable def c3544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdf0c83f13ff00f13334f3c33f03f000c00f030f03fc
noncomputable def c3544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff833f33fccfef3fbc3ef3cbff2fcf8ffe
noncomputable def c3544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3544tl c3544tr
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544tl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tl.values = true := by
  decide +kernel
theorem c3544tr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tr.values = true := by
  decide +kernel
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3544tl c3544tr (by decide +kernel) c3544tl_closed c3544tr_closed
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 21762796677
noncomputable def c3545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff20cffc32fccbcf203c4ccd00c0c3c3cf0fcd
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  decide +kernel
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 23049196677
noncomputable def c3546tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca063479d4d8cc8d1f35363300029d4d89c00000000600002800048c8d1e0002270002cd4d89c
noncomputable def c3546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d1ea6cd5163478007545000aa6cd514b1a29b37a9000a001d494b1a00077a97c68001dea5f1a29b37a9
noncomputable def c3546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43676289) c3546tll c3546tlr
noncomputable def c3546trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1627536748058b66aa36a3e2d9aa8d805880eaa36a3e20000e080001d4d38200013534e0a8f880eaa36
noncomputable def c3546trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c68d9a9afdf1a00ea6bf2c68d9a9afc000366a6970163353674a8f8cd4d9d2000003a9a5cb1a00ea6bf
noncomputable def c3546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815516006866) c3546trl c3546trr
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa6ce6a69d4d6cd403a80038000), (unpackWindows 7 3 5 0xf8d0b1a51f101631a3c0028000), c3546t⟩
theorem c3546tll_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tll.values = true := by
  decide +kernel
theorem c3546tlr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tlr.values = true := by
  decide +kernel
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43676289) c3546tll c3546tlr (by decide +kernel) c3546tll_closed c3546tlr_closed
theorem c3546trl_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546trl.values = true := by
  decide +kernel
theorem c3546trr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546trr.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815516006866) c3546trl c3546trr (by decide +kernel) c3546trl_closed c3546trr_closed
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 23052396677
noncomputable def c3547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001d494b3b80079c40000000ca0400029e7281000a753e670acb80079c400000000600002800048cbcee0002672ecb80079c4
noncomputable def c3547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277980003829dd803c6f8405980f1be101520000e0805600f1be1bcee001d5359798007bd19de6001ef4597600f1be1
noncomputable def c3547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771886183757) c3547tll c3547tlr
noncomputable def c3547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277600eac3e2cf0001e2a805600eac3e65d803ab0f8acc00078aa0000753ce099798000a1e9de6000287aecc00078aa
noncomputable def c3547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277980ea7df000003a9e5c05980ea7df65e603a9f7cb3b9d4f64e000a753d938acb9d4f64ebb2e753d93af3b9d4f64e
noncomputable def c3547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025934910) c3547trl c3547trr
noncomputable def c3547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245384663938) c3547tl c3547tr
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9e03a80038000), (unpackWindows 12 3 5 0xbcee59deecb95979de6cbcc059ceec65d802b00028000), c3547t⟩
theorem c3547tll_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547tll.values = true := by
  decide +kernel
theorem c3547tlr_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547tlr.values = true := by
  decide +kernel
theorem c3547tl_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771886183757) c3547tll c3547tlr (by decide +kernel) c3547tll_closed c3547tlr_closed
theorem c3547trl_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547trl.values = true := by
  decide +kernel
theorem c3547trr_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547trr.values = true := by
  decide +kernel
theorem c3547tr_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025934910) c3547trl c3547trr (by decide +kernel) c3547trl_closed c3547trr_closed
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 2) c3547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245384663938) c3547tl c3547tr (by decide +kernel) c3547tl_closed c3547tr_closed
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 23061996677
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c43f13334cfc00c0c3c3cf0ffc
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc3bcceff3bff2fcc80f2f3cbc0e
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 23065196677
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f343f13034f0d33f0ffc00c0c3c3cf00f1
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcceff3803fffcbc0efcc80f2f3cbf0e
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 23068396677
noncomputable def c3550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0c83f13334fcd33f0ffc00c0c3c3cf00f1
noncomputable def c3550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0cfcf0efc3bcce0038c0e03cbcf2ffcbc0e
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3550t⟩
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tl.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tr.values = true := by
  decide +kernel
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 23077996677
noncomputable def c3551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340f10fc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe03f8cfefffbc3ef3cbff2fcc8fcdff37c3203cbf3e
noncomputable def c3551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3551tl c3551tr
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3551t⟩
theorem c3551tl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tl.values = true := by
  decide +kernel
theorem c3551tr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tr.values = true := by
  decide +kernel
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3551tl c3551tr (by decide +kernel) c3551tl_closed c3551tr_closed
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 23081196677
noncomputable def c3552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c3552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37ff13037c0d03c7cf1fff3c31fcc43f1
noncomputable def c3552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3552tll c3552tlr
noncomputable def c3552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f2f3cbff2ff37c323337ccd3f37f32
noncomputable def c3552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c3552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3552trl c3552trr
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3552t⟩
theorem c3552tll_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tll.values = true := by
  decide +kernel
theorem c3552tlr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tlr.values = true := by
  decide +kernel
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3552tll c3552tlr (by decide +kernel) c3552tll_closed c3552tlr_closed
theorem c3552trl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552trl.values = true := by
  decide +kernel
theorem c3552trr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552trr.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3552trl c3552trr (by decide +kernel) c3552trl_closed c3552trr_closed
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 23084396677
noncomputable def c3553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc8fcd3337ccdff34ffc03c4f3c00c0c3c33f03f1
noncomputable def c3553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffe33fbcfe0cfcf3efcf8c3ef3cbff2f0f80fe
noncomputable def c3553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3553tl c3553tr
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3553t⟩
theorem c3553tl_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tl.values = true := by
  decide +kernel
theorem c3553tr_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tr.values = true := by
  decide +kernel
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3553tl c3553tr (by decide +kernel) c3553tl_closed c3553tr_closed
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 23093996677
noncomputable def c3554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c43f13334cfc00c0c3c3cf0ffc
noncomputable def c3554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2fcc80f2f3cbc3e
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3554t⟩
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  decide +kernel
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 23097196677
noncomputable def c3555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c43f13334cfc00c0c3c3cf0ffc
noncomputable def c3555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfbcfefffbff2fcc80f2f3cbc3e
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3555t⟩
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  decide +kernel
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 23100396677
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83f13334fcd33f0ffc00c0c3c3cf00f1
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0cffcfe0ff8ffef0fbf3ef3c83f2ffc8cfe
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 24706796677
noncomputable def c3557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cffcf2f0cbf32ffc80f13334c3c00c03303cf0fcd
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3557t⟩
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  decide +kernel
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 24834796677
noncomputable def c3558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cffcf20ccbf32ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  decide +kernel
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 25026796677
noncomputable def c3559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc33ffccbcf2ffc8ccd3f34f3c00c0c3c03c7c32
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  decide +kernel
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 25090796677
noncomputable def c3560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03ff3cbc32fccbff23334c0d3c34f3c00c0c3c03c4fcd
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3560t⟩
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  decide +kernel
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 10271636677
noncomputable def c3561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0c8c0e003ccfd00c0c3c03c4032
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3561t⟩
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  decide +kernel
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 10303636677
noncomputable def c3562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cf3ef3c8c3ef03c3323ff7c3203c403030f0f3c33f7f32
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3562t⟩
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  decide +kernel
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 12034836677
noncomputable def c3563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f33f403200c0c3c03c7c32
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  decide +kernel
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 23055636677
noncomputable def c3564tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff430fd00ff433fd0fff000f1000c0303c0cff00ff1
noncomputable def c3564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce00f383ff23ffc830ce0cfc8f3f20c3c8f0f200fc80ff2
noncomputable def c3564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3564tll c3564tlr
noncomputable def c3564trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ff0c3fcf03f003fcc0ff3ff38c03f3cf380fce0ff3bc03f
noncomputable def c3564trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffccffff3ffc3fff0cffcf3ff00ffcc3fff0ffc0fff
noncomputable def c3564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c3564trl c3564trr
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3564t⟩
theorem c3564tll_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tll.values = true := by
  decide +kernel
theorem c3564tlr_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tlr.values = true := by
  decide +kernel
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3564tll c3564tlr (by decide +kernel) c3564tll_closed c3564tlr_closed
theorem c3564trl_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564trl.values = true := by
  decide +kernel
theorem c3564trr_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564trr.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c3564trl c3564trr (by decide +kernel) c3564trl_closed c3564trr_closed
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 24450836677
noncomputable def c3565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcc3ff0fccfff0c8cfd0ff40f100c0c3c03f43c3
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3565t⟩
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  decide +kernel
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 24706836677
noncomputable def c3566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8f3c00c033030f00f1
noncomputable def c3566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3fffc83c3f0fccff
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3566t⟩
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  decide +kernel
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 24834836677
noncomputable def c3567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff7c320cc80f100c0c3c3cf0cfd
noncomputable def c3567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3fffc83c3f0fccff
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3567t⟩
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tl.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tr.values = true := by
  decide +kernel
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 25090836677
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffdf0c80f100c0c3c33f43f3
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 1295652677
noncomputable def c3569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccfdf0c8ccecff00f100c0c3c0ff30f1
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3569t⟩
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  decide +kernel
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 2575652677
noncomputable def c3570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fcf0fc0303c00ff303f0000c0303000fc0c3f0
noncomputable def c3570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4f3fcf0ff033fcccff3f3fc
noncomputable def c3570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c3570tll c3570tlr
noncomputable def c3570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f43ff1c3fc4cff1f3fc73ff1
noncomputable def c3570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003ff0ce3003f30cecc3f4f0320c338f0ce
noncomputable def c3570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3570trl c3570trr
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3570t⟩
theorem c3570tll_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tll.values = true := by
  decide +kernel
theorem c3570tlr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tlr.values = true := by
  decide +kernel
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c3570tll c3570tlr (by decide +kernel) c3570tll_closed c3570tlr_closed
theorem c3570trl_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570trl.values = true := by
  decide +kernel
theorem c3570trr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570trr.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3570trl c3570trr (by decide +kernel) c3570trl_closed c3570trr_closed
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 3855652677
noncomputable def c3571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03ccfd00cbc32cff00f100c0c3c0ff30f1
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3571t⟩
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  decide +kernel
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 7695652677
noncomputable def c3572t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0ce3003cf032003f430fd0c33800f100ff033fc00fc000300c0c0f0300c0f00ff1
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3572t⟩
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 2) c3572t.values = true := by
  decide +kernel
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 8975652677
noncomputable def c3573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccfdf0c8cce0ff0c3100c3c3030f00f1
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  decide +kernel
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 10255652677
noncomputable def c3574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3c338c00f3c0c830fd0c0c830ce03fc433fc003c4303c000c003f000ff000fd
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3574t⟩
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574t.values = true := by
  decide +kernel
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 15375652677
noncomputable def c3575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b03fc3c4cfdf0cb3fc30c4c3c00c3c300ff00f1
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3575t⟩
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  decide +kernel
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 16655652677
noncomputable def c3576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1305deb7ac05c177adeb0000780f7ac05c1603deb01f0580f7ac001537adeb0000000ed79400017ab5e50002800048c000000006000005ead180000b7ab523130580f7ac0
noncomputable def c3576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef56bd00015bd5af60b856f5bad03e07bd6eb4a9856f5bad03e15bd6eb4002d6f56a52a607bd6eb400055a3281001f7adeb000000003281000a001da960b81ef5bad
noncomputable def c3576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131879492288) c3576tll c3576tlr
noncomputable def c3576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f05800785e4c167bd6179305800785e01535bd60d8007d6f58365c16001e178007800783601527bd60d9709800038203e0001ef3405480003827c260000e080079ef5836
noncomputable def c3576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82e17add75c0f85eb75d782e003dd75c0f800f75d72a617add75e0b8000099f03e0000267d705d6f585e7c167bd6179305d6f585e7c175bd6178a9800f75d7
noncomputable def c3576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582056822878) c3576trl c3576trr
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248415411149) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc07bd6f53deb7ab40038000), (unpackWindows 10 3 5 0xf841702a60003df05ae0b4c1602a40028000), c3576t⟩
theorem c3576tll_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tll.values = true := by
  decide +kernel
theorem c3576tlr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tlr.values = true := by
  decide +kernel
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131879492288) c3576tll c3576tlr (by decide +kernel) c3576tll_closed c3576tlr_closed
theorem c3576trl_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trl.values = true := by
  decide +kernel
theorem c3576trr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576trr.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582056822878) c3576trl c3576trr (by decide +kernel) c3576trl_closed c3576trr_closed
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 2) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248415411149) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 20495652677
noncomputable def c3577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c030f03c3c0f3f0
noncomputable def c3577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff40ff10c3f43ffc00ff033fc03ff000f1
noncomputable def c3577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c3577tll c3577tlr
noncomputable def c3577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3830ce03ff43ffd3c0c8f0ce
noncomputable def c3577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c3577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3577trl c3577trr
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3577t⟩
theorem c3577tll_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577tll.values = true := by
  decide +kernel
theorem c3577tlr_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577tlr.values = true := by
  decide +kernel
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c3577tll c3577tlr (by decide +kernel) c3577tll_closed c3577tlr_closed
theorem c3577trl_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577trl.values = true := by
  decide +kernel
theorem c3577trr_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577trr.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3577trl c3577trr (by decide +kernel) c3577trl_closed c3577trr_closed
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 2) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 21775652677
noncomputable def c3578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bccef3f7cf133f7c3203c4ffcfff3c3c00c0c3c0ff0cf1
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3578t⟩
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  decide +kernel
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 23055652677
noncomputable def c3579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40ffc0fff003fc000c00ff00c0f033fc
noncomputable def c3579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c8f0320c3c80ffd0c3f403fd0cff43ffd
noncomputable def c3579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3579tll c3579tlr
noncomputable def c3579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3830ce3cfc83ff23ffc8f0ce
noncomputable def c3579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c3579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3579trl c3579trr
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3579t⟩
theorem c3579tll_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579tll.values = true := by
  decide +kernel
theorem c3579tlr_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579tlr.values = true := by
  decide +kernel
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3579tll c3579tlr (by decide +kernel) c3579tll_closed c3579tlr_closed
theorem c3579trl_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579trl.values = true := by
  decide +kernel
theorem c3579trr_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579trr.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3579trl c3579trr (by decide +kernel) c3579trl_closed c3579trr_closed
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 2) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 10271652677
noncomputable def c3580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fcef3cbc32fccbff23ff40f133f4f3c00c0c3c0ff0032
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3580t⟩
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  decide +kernel
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 1327652677
noncomputable def c3581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fbcfdf3c4cfdf0c80f13ff3ffcf0f0030c0c0c3c0ff0cf1
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3581t⟩
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  decide +kernel
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 2607652677
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd03ff3c031003c4fff00c0f0f0f0000c330303cfc003fc
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fff8f00f3c33cf0320c3fbcffdf0ff433fd0fff433fe
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 3887652677
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fb03233f7cfdf0c8cf1fff00f10ff003030f3c3c3ff3cf1
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 7727652677
noncomputable def c3584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3233f80f100c0c3c0ff0cfd
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3584t⟩
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  decide +kernel
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 14127652677
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 15407652677
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 16687652677
noncomputable def c3587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f7c3233fbffc03c43fc00c0c3c3ff0cfd
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3587t⟩
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  decide +kernel
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 21807652677
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f80f100c0c3c0ff0cfd
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 23087652677
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f80f100c0c3c0ff0cfd
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 10303652677
noncomputable def c3590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffef3c8332fccbff23ff40f133f4f3c00c0c3c0ff3c32
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3590t⟩
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  decide +kernel
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 1295660677
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1fcff000f1f03c7303c000c300300c0f033fc
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c0c8f0cefc33803fdfffc430fdcc3f7c3fd
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 2) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 2) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 2) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 3855660677
noncomputable def c3592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1003c7c0f103fc433fc000c0303ccc0f3f3fc
noncomputable def c3592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c0c8f0cefc33bc3fd0c3f730fd00ff70032
noncomputable def c3592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3592tl c3592tr
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3592t⟩
theorem c3592tl_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592tl.values = true := by
  decide +kernel
theorem c3592tr_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592tr.values = true := by
  decide +kernel
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3592tl c3592tr (by decide +kernel) c3592tl_closed c3592tr_closed
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 7695660677
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cef003c30fd00ff4f0320cff000f1000c0f0300c0f00ff1
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 8975660677
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc430fd3fcc4f0313ccc400f10cff3fff00c0f3f0f0000c3f030fcfc03ffc
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003cf3ce3ff3bc0cf3c0c83ffd3fff4f3fd00ff433fd03ff4f0ce
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 2) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 2) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 2) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 10255660677
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c03fd3c0c8f0ce003c40ff1000c0303c0cff030fd
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 2) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 15375660677
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1cc0c400f103fc433fc000c0f0300c0f3f3fc
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcf0cefc33bc3fd0c3f730fd00ff4f032
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 2) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 2) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 2) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 20495660677
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd00ff43ffc003c40ff13ffc0303c000c0f0f03cfc033fc
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff3c338f3ce03ff43ffd3c0c8ffce
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 2) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 2) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 2) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 21775660677
noncomputable def c3598tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5b4a0400000eb6950000000ca04afb8000cd4be6e00033500001d6d2812beeb6af330afb80ebcccbe6e03af33000280eb7b400000000600002800048c000ab6aded2f9badabccc
noncomputable def c3598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x337c8015bc1015e03adb740578015bc17df2d5cef0737cb573bc17df20056f05f7c9d73bc1cdf275cef04002b56d5bd000a001d6940029d6d5bd015e75cef04057b573bc1
noncomputable def c3598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47888021) c3598tll c3598tlr
noncomputable def c3598trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcdf20000e08057800782e01520000e08afbb56d5e5be6ed5b5795f7c80003822bee75b5794afb80075e5be6e001d795f7cadab6ddcdf203adb74057adab6ddcdf2b6adb76f9b9d6d5e5
noncomputable def c3598trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf82dab9b7be60b6ae6dcaf800eb9b72be00002a7ef980000a9fbe6003ae6dc057b56d82e7df2d5b60b9f7c9d6d82ecdf2001e0b80579d6d82ecdf275b60bb37cb56d82e
noncomputable def c3598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163724023854) c3598trl c3598trr
noncomputable def c3598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163724957405) c3598tl c3598tr
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab69d6d5b5603ac0038000), (unpackWindows 7 3 5 0x19be5f7cdf372bee02bc0028000), c3598t⟩
theorem c3598tll_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tll.values = true := by
  decide +kernel
theorem c3598tlr_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tlr.values = true := by
  decide +kernel
theorem c3598tl_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47888021) c3598tll c3598tlr (by decide +kernel) c3598tll_closed c3598tlr_closed
theorem c3598trl_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598trl.values = true := by
  decide +kernel
theorem c3598trr_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598trr.values = true := by
  decide +kernel
theorem c3598tr_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163724023854) c3598trl c3598trr (by decide +kernel) c3598trl_closed c3598trr_closed
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163724957405) c3598tl c3598tr (by decide +kernel) c3598tl_closed c3598tr_closed
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 23055660677
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff430fd00ff433fd0fff000f1000c0303c0cff00ff1
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff3c338f3ce3c3c8f3f23ffc8ffce
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 2) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 2) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 2) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 7727660677
noncomputable def c3600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff4f3fd3c3f40ff10c3f403fd0fff0ff3c0cff0f03c000c0303c3ccf000f1
noncomputable def c3600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf3fffcffc03cf3fe3fffbf0cffffcbf0f2fcfc8f0320fff4fffdfc0c8f0fe
noncomputable def c3600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3600tl c3600tr
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3600t⟩
theorem c3600tl_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tl.values = true := by
  decide +kernel
theorem c3600tr_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600tr.values = true := by
  decide +kernel
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3600tl c3600tr (by decide +kernel) c3600tl_closed c3600tr_closed
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 9007660677
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc03c30fd00ff4f032003c40ff1000c0303c0cff0f03d
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 2) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 15407660677
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd3c3f7f03d0c3f7f0fd003c43ffcfc0c4303c000c3f0300cff00ff1
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3cff8fffefc3fffffd3c0c83ffdfcff40ffd3fff4f0fe
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 2) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 16687660677
noncomputable def c3603tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001d6940005d6d281000003ada5400066eb695000b9baded0000000328100000000600002800048c000a03aded00001d6d281
noncomputable def c3603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2be37cdf336719e6f9bc52be27cdf3363389f37ccd9c6603e6f14057e6f9bc5000b7cdd6f405780f9bc57c6603e6f15f19e6f9bc5
noncomputable def c3603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703821245) c3603tll c3603tlr
noncomputable def c3603trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c66001e3980579f378ae015f7cde2b9f1980078e67c6a0000e0a71a80003822be2001f3563388007cd501520000e0805780078ae
noncomputable def c3603trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2338e6f99df2be203e677e33880f99df2be39be677caf88000a9f9c667cde399f19df378e69c677cde39a3388000a9f
noncomputable def c3603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137181616358) c3603trl c3603trr
noncomputable def c3603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420448132301) c3603tl c3603tr
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf203e6f9b9f37cdd603ac0038000), (unpackWindows 7 3 5 0x138cdf19c6712be202bc0028000), c3603t⟩
theorem c3603tll_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603tll.values = true := by
  decide +kernel
theorem c3603tlr_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603tlr.values = true := by
  decide +kernel
theorem c3603tl_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703821245) c3603tll c3603tlr (by decide +kernel) c3603tll_closed c3603tlr_closed
theorem c3603trl_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603trl.values = true := by
  decide +kernel
theorem c3603trr_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603trr.values = true := by
  decide +kernel
theorem c3603tr_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137181616358) c3603trl c3603trr (by decide +kernel) c3603trl_closed c3603trr_closed
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 2) c3603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420448132301) c3603tl c3603tr (by decide +kernel) c3603tl_closed c3603tr_closed
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 21807660677
noncomputable def c3604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff430fd3c3f403fd0fff000f1000c0303c0cff00ff1
noncomputable def c3604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff03ffc3fff3ff3c3f8f3fe0fff4fffd3c0c8fffe
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3604t⟩
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 2) c3604tl.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 2) c3604tr.values = true := by
  decide +kernel
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 2) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 23087660677
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc03fd3c0c8f0fe003c40ff1000c0303c0cff030fd
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 1295668677
noncomputable def c3606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7cff13ffc40ff1c03c7c0f1c3fc7f3fc0cff333fc0c0f00030c00c0003ccc0f000f1
noncomputable def c3606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033fc00f0033f03cefc33803cef0f3bc3f200fcb03f20c0cb00fd0c3f730fd3c0c8f0ce
noncomputable def c3606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c3606tl c3606tr
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3606t⟩
theorem c3606tl_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tl.values = true := by
  decide +kernel
theorem c3606tr_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606tr.values = true := by
  decide +kernel
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 2) c3606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c3606tl c3606tr (by decide +kernel) c3606tl_closed c3606tr_closed
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 7695668677
noncomputable def c3607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfffcbf32f3c83ce3ff40f133f4c3c00c03303cf3c32
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3607t⟩
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  decide +kernel
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 8975668677
noncomputable def c3608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc0303cfcfc03ff03ffc3f0f00cfc030f0000c3f0303c3c0f3f0
noncomputable def c3608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd3fcc400f103fc4f33103cc403310fff0f0310ccc43f31
noncomputable def c3608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3608tll c3608tlr
noncomputable def c3608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf380fce3c33803ce0cf38fffd3c0c80ffd0cff4f3fd0fff40ff2
noncomputable def c3608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3cc3cff0f3c0fcf3033fc0cf3ff3bc00f0033c03cf
noncomputable def c3608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c3608trl c3608trr
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3608t⟩
theorem c3608tll_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608tll.values = true := by
  decide +kernel
theorem c3608tlr_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608tlr.values = true := by
  decide +kernel
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3608tll c3608tlr (by decide +kernel) c3608tll_closed c3608tlr_closed
theorem c3608trl_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608trl.values = true := by
  decide +kernel
theorem c3608trr_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608trr.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c3608trl c3608trr (by decide +kernel) c3608trl_closed c3608trr_closed
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 2) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 10255668677
noncomputable def c3609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfffcbf32f3c83cef0c8cfd3ff4f3c00c0c3c03c4332
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3609t⟩
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  decide +kernel
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 14095668677
noncomputable def c3610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff0c83ce03c403030f0cfd
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3610t⟩
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  decide +kernel
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 15375668677
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fff0c80ce0f380f130f4c3c00c3c3030c4cfd
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 20495668677
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd0cff400f10cff03ffc03fc40ff03ffc003f0000c0f0f03cfc0303c
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc0fce3ff3803ce3c0c8f0ce3cf3bc03f
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 23055668677
noncomputable def c3613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f23cfc8f0320cff43ffd3c3c800f103fc433fc000c0303c0fff030fd
noncomputable def c3613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc0fce3ff3803ce3ffc8f0ce3cf3bc03f
noncomputable def c3613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3613tl c3613tr
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3613t⟩
theorem c3613tl_closed : every (GhostNGram.checkLocal c3613M c3613S 2) c3613tl.values = true := by
  decide +kernel
theorem c3613tr_closed : every (GhostNGram.checkLocal c3613M c3613S 2) c3613tr.values = true := by
  decide +kernel
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 2) c3613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3613tl c3613tr (by decide +kernel) c3613tl_closed c3613tr_closed
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 415668677
noncomputable def c3614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38303fccbcf2ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3614t⟩
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  decide +kernel
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 543668677
noncomputable def c3615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0fcf2f0cbf32ffc8cfd3ff4f3c00c0c3c03c4032
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3615t⟩
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  decide +kernel
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 607668677
noncomputable def c3616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0fff2fccbcf20f38cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3616t⟩
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  decide +kernel
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 1119668677
noncomputable def c3617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38333fccbcf2ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3617t⟩
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  decide +kernel
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 1247668677
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30f3bcf2ffc8333f0c8cfd3ff4f3c00c0c3c03c7f32
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 2607668677
noncomputable def c3619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd0c3f7c03d03fc4c03d303f43ffcf00c4303c000c330300cff000f1
noncomputable def c3619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff4f032f3ff43ffd3fff7f3fd03ff433fd30ff7c3fd3cff4cffd
noncomputable def c3619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3619tll c3619tlr
noncomputable def c3619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8f3fe3ffcbfff23c3fbf3f203fc833f23c3cbf0f23cfc83ff2
noncomputable def c3619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcf3cf3ff3cf0ff3c30cffc33ffffe0fff8fffefc03c33cf
noncomputable def c3619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3619trl c3619trr
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3619t⟩
theorem c3619tll_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619tll.values = true := by
  decide +kernel
theorem c3619tlr_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619tlr.values = true := by
  decide +kernel
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3619tll c3619tlr (by decide +kernel) c3619tll_closed c3619tlr_closed
theorem c3619trl_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619trl.values = true := by
  decide +kernel
theorem c3619trr_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619trr.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3619trl c3619trr (by decide +kernel) c3619trl_closed c3619trr_closed
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 2) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
