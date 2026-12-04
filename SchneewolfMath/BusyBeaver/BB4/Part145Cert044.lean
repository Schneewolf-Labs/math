import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3549M : Machine 4 := unpackMachine4 5378676477
noncomputable def c3549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f3fdc0c800303c70f100c0cf030303fd
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3549t⟩
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  decide +kernel
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 5506676477
noncomputable def c3550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0300f1c3c7cf000c303033c0c0c
noncomputable def c3550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333fffd0ff73fd3ff7032
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3550t⟩
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tl.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tr.values = true := by
  decide +kernel
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 5570676477
noncomputable def c3551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd03c4c31f0c70f100c7cf03033c3000c0c3033c3031
noncomputable def c3551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03fffdc0cb3fdf3f43fd3ff4003
noncomputable def c3551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3551tl c3551tr
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3551t⟩
theorem c3551tl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tl.values = true := by
  decide +kernel
theorem c3551tr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tr.values = true := by
  decide +kernel
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3551tl c3551tr (by decide +kernel) c3551tl_closed c3551tr_closed
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 5634676477
noncomputable def c3552t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf300cb00033003c00f1000c030f00c03003fd
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3552t⟩
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 2) c3552t.values = true := by
  decide +kernel
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 5698676477
noncomputable def c3553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cccf300c003c00c00fcff70f10ff4c0c00c0cf003c7032
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3553t⟩
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  decide +kernel
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 5826676477
noncomputable def c3554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c033cff7032c0cf0fdc3c40fd303003030c0cf003c43fd
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3554t⟩
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  decide +kernel
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 5890676477
noncomputable def c3555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf3c0c0c00c3c3033c0c31
noncomputable def c3555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00ff03cccfc0c8033cff4ffdfff7033
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3555t⟩
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  decide +kernel
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 6018676477
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70f10ff4c0c00c0cf0f3c00f1
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc33fff703200cfc33
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 6210676477
noncomputable def c3557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f3fdc0c803303c70f100c0cf030303fd
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3557t⟩
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  decide +kernel
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 6338676477
noncomputable def c3558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf3fdc0c803303c70f100c0cf030303fd
noncomputable def c3558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cfc03c0cfcfccff3003f0cf
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3558t⟩
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  decide +kernel
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 7695476477
noncomputable def c3559tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff00c0300ff00cfc0f3f00ffc030f03c3c0c330000c0c03033cc003f0
noncomputable def c3559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff100ff430f10ff3000f10f3c43f0c3fc30f30c00c30330c03c3033cc
noncomputable def c3559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c3559tll c3559tlr
noncomputable def c3559trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff2f3fcbc3f200fc8c3f203fc800f2303c8c03203ff43ffdf00cbc0f2
noncomputable def c3559trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cffcf0cf3cf3cfc3f3c30cf3c33f000f30f38cfcec033f03cf
noncomputable def c3559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3559trl c3559trr
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3559t⟩
theorem c3559tll_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tll.values = true := by
  decide +kernel
theorem c3559tlr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlr.values = true := by
  decide +kernel
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c3559tll c3559tlr (by decide +kernel) c3559tll_closed c3559tlr_closed
theorem c3559trl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trl.values = true := by
  decide +kernel
theorem c3559trr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trr.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3559trl c3559trr (by decide +kernel) c3559trl_closed c3559trr_closed
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 9090676477
noncomputable def c3560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf70f100f703d303303100c0c3033c00f1
noncomputable def c3560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf300ccc3303f3fd03f70fd0ff7032
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3560t⟩
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tl.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tr.values = true := by
  decide +kernel
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 9218676477
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3df0f70f130f433df0c4c0c30c4cf000c3c30f3c00f1
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff30fc03330f00f000fffdc0cb3fdf3f43fd3ff7003
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 9410676477
noncomputable def c3562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff7032330c0f100c0cf0303033d
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3562t⟩
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  decide +kernel
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 9538676477
noncomputable def c3563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd0ff403d00c40f10cf4ff03030f3000c0c3033c0f0c
noncomputable def c3563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30f003cc0f3c3cf03330f3f2cccb0f2300cfc3
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  decide +kernel
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 9666676477
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4c0c00c0cf0f3c3c0c
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333f0320ff4ffdfff4cf3
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 9730676477
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4c0cf0c4cf000c3c30f3c00f1
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cfc0ffff7032f3f43fd3ff7c33
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 9858676477
noncomputable def c3566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d30300f100c0cf0f3c0c3d
noncomputable def c3566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc333ff7ffdc0c8cf3
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3566t⟩
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  decide +kernel
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 10050676477
noncomputable def c3567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703233cc0f100c0cf0303033d
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3567t⟩
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  decide +kernel
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 10178676477
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf3fcf03233ccccf0cf433103c4ff000c0cf030303fd
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 10249076477
noncomputable def c3569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f0320c380f100c0cf030303fd
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3569t⟩
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  decide +kernel
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 10265076477
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c00c40f133c0ff000c0c303cc0c0c
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccfcfc800ec0cb332c3c830e
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 10281076477
noncomputable def c3571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c0c00c0cf0f3c3c0c
noncomputable def c3571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff3e333c33e3ff7ffdc0c8f3e
noncomputable def c3571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3571tl c3571tr
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3571t⟩
theorem c3571tl_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tl.values = true := by
  decide +kernel
theorem c3571tr_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tr.values = true := by
  decide +kernel
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3571tl c3571tr (by decide +kernel) c3571tl_closed c3571tr_closed
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 11586676477
noncomputable def c3572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333f3f2cccb0f2000c3fd3c300f13fc00300cc0cf03033032
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3572t⟩
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  decide +kernel
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 11650676477
noncomputable def c3573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c3573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fcfc8003c0cb332c3c800f
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  decide +kernel
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 11778676477
noncomputable def c3574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c83fdc0cb3323030f0c00c0cf03fc00f1
noncomputable def c3574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0f0c00f000c303030c30f
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3574t⟩
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tl.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tr.values = true := by
  decide +kernel
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 11906676477
noncomputable def c3575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccfcfcb332c3c80030ff4f0c03c4ff000c0cf03033032
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3575t⟩
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  decide +kernel
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 11970676477
noncomputable def c3576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4f0c00c40f133c0ff000c0c303cc0c0c
noncomputable def c3576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf000c00fcccb0f2cfc8c0f
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3576t⟩
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tl.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tr.values = true := by
  decide +kernel
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 12098676477
noncomputable def c3577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccfcfcb332c3c80030ff4f0c03c4ff000c0cf03033032
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3577t⟩
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  decide +kernel
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 12226676477
noncomputable def c3578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4f0c03c40fd33c0ff000c0c303cc0c0c
noncomputable def c3578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00fcccb0f2cfc8c0f
noncomputable def c3578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3578tl c3578tr
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3578t⟩
theorem c3578tl_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tl.values = true := by
  decide +kernel
theorem c3578tr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tr.values = true := by
  decide +kernel
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3578tl c3578tr (by decide +kernel) c3578tl_closed c3578tr_closed
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 12290676477
noncomputable def c3579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f43fd3cc4f0c30c40f1ffc3cf03fc3f3000c3c3033c0c0c
noncomputable def c3579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccff03c00f303f3f2cccb0f200cc30f
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3579t⟩
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tl.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tr.values = true := by
  decide +kernel
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 12418676477
noncomputable def c3580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2cfcb0323ff7ffdccc80f13030f0c3fc003033c3cf0ffc03fd
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccf303fff3003ff33f0ccf33f3cfc0f
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3580t⟩
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  decide +kernel
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 12610676477
noncomputable def c3581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccfcfcb332c3c80330ff4f0c03c4ff000c0cf03033032
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3581t⟩
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  decide +kernel
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 12738676477
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c0f3c3cb3f200cc3f3
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 14082676477
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ff7ffdc0cbc0c03c7cf000c0cf030303fd
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 15426676477
noncomputable def c3584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c0c03c7cf000c303033c0c0c
noncomputable def c3584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffffdf0f43fd3ff7032
noncomputable def c3584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3584tl c3584tr
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3584t⟩
theorem c3584tl_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tl.values = true := by
  decide +kernel
theorem c3584tr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tr.values = true := by
  decide +kernel
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3584tl c3584tr (by decide +kernel) c3584tl_closed c3584tr_closed
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 15490676477
noncomputable def c3585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf0c40f1c3c7cf03033c3000c0c3033c3031
noncomputable def c3585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fcffdfff43fd33f7cfdcff7032
noncomputable def c3585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3585tl c3585tr
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3585t⟩
theorem c3585tl_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tl.values = true := by
  decide +kernel
theorem c3585tr_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tr.values = true := by
  decide +kernel
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3585tl c3585tr (by decide +kernel) c3585tl_closed c3585tr_closed
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 15554676477
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0323ff7ffdf00c0f1f0f7cf000c0cf030303fd
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 15618676477
noncomputable def c3587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70f1f0f4c0c00c0cf0f3c00f1
noncomputable def c3587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc0033ff7ffdc0cb003
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3587t⟩
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tl.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tr.values = true := by
  decide +kernel
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 15746676477
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0c8ffdfff7c03f0f7c0c03c7cf000c0cf030303fd
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 15810676477
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0c8ffdfff7c03f0f40f130f7cf000c0cf030303fd
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 15938676477
noncomputable def c3590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c3590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ff0320ff4ffdfff7c03
noncomputable def c3590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3590tl c3590tr
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3590t⟩
theorem c3590tl_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tl.values = true := by
  decide +kernel
theorem c3590tr_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tr.values = true := by
  decide +kernel
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3590tl c3590tr (by decide +kernel) c3590tl_closed c3590tr_closed
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 16066676477
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff7c33
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 16130676477
noncomputable def c3592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c3592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff7c33
noncomputable def c3592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3592tl c3592tr
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3592t⟩
theorem c3592tl_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592tl.values = true := by
  decide +kernel
theorem c3592tr_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592tr.values = true := by
  decide +kernel
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3592tl c3592tr (by decide +kernel) c3592tl_closed c3592tr_closed
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 16258676477
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0323ff7ffdf0cc0f1f0f7cf000c0cf030303fd
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 16450676477
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c0c
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff7c33
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 16578676477
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0323ff7ffdf0cc0f1f0f7cf000c0cf030303fd
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 16649076477
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fd00c703103c4c0c3330cf000c0c30f3c3ccc
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff00ef038c3ffff70320ff73fd3ff7c32
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 16681076477
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd30c7c3103c4c0c3330cf000c3c30f3c3ccc
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03ef0fbc3ffff70320ff73fd3ff7c32
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 16703476477
noncomputable def c3598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff032f0f80f100c0cf030303fd
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3598t⟩
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  decide +kernel
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 17986676477
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c0c03c7cf000c303033c0c0c
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff7c03
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 18050676477
noncomputable def c3600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf3c0c0c00c0c3033c3031
noncomputable def c3600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ff032cff4ffdfff7c03
noncomputable def c3600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3600tl c3600tr
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3600t⟩
theorem c3600tl_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tl.values = true := by
  decide +kernel
theorem c3600tr_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tr.values = true := by
  decide +kernel
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3600tl c3600tr (by decide +kernel) c3600tl_closed c3600tr_closed
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 18114676477
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03fff7032f0fc0f10ff7cf000c0cf03030ffd
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 18178676477
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70f10ff4c0c00c0cf0f3c00f1
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff003fff7032000fc03
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 18306676477
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00fffdc0cbc3f0ff7c0c03c7cf000c0cf03030ffd
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 18370676477
noncomputable def c3604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffc0c8ffdfff7c03f0f40f130f7cf000c0cf030303fd
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  decide +kernel
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 18498676477
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ff032f00fc3f3ff40f10ff7cf000c0cf03033ffd
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 18626676477
noncomputable def c3606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff0323ff7ffdf0cfcfd03c4cfdf3c0030f0c0cf030303fd
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3606t⟩
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  decide +kernel
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 18690676477
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103c7cf000c3c3033c0c0c
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff7c33
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 18818676477
noncomputable def c3608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33fff7032f0fc0f10ff7cf000c0cf03030ffd
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3608t⟩
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  decide +kernel
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 19010676477
noncomputable def c3609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffc0c8ffdfff7c33f3f40f133f7cf000c0cf030303fd
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3609t⟩
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  decide +kernel
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 19138676477
noncomputable def c3610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33fff7032f0fc0f10ff7cf000c0cf03030ffd
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3610t⟩
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  decide +kernel
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 21762676477
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ff7032303003033c00f1
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 23055476477
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc8c0f200fc80ffd03fc403fd300c83fcc0c03033cc03fc000300c3c033f00ffc000f1
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc0fffc3fff03ff0c3fc03ff0cffc00ff33f3b003f30f38cff23033803ce03f3b00ff
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 2) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 23065076477
noncomputable def c3613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fdc0c83ce303033100c0cf03fc00f1
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3613t⟩
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  decide +kernel
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 23087476477
noncomputable def c3614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff0320ff80f100c0cf030303fd
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3614t⟩
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  decide +kernel
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 24450676477
noncomputable def c3615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc0fd0ff4c0c00c0cf003c7032
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3615t⟩
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  decide +kernel
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 24578676477
noncomputable def c3616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff03c43fd00c0cf03033032
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3616t⟩
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  decide +kernel
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 24706676477
noncomputable def c3617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fff3f2cccb0f20f0c3fd3c300f13fc00300cc0cf03033032
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3617t⟩
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  decide +kernel
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 24770676477
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfffc0c83c333fc33103c4ff000c0cf030303fd
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 24898676477
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4c0c00c0cf03fc0f0c
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc303c3cb3f2000c3c3
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 25090676477
noncomputable def c3620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff4cfd0ff4c0c00c0cf003c7032
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3620t⟩
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  decide +kernel
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 25218676477
noncomputable def c3621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff03c43fd00c0cf03033032
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3621t⟩
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  decide +kernel
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 25538676477
noncomputable def c3622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff03c43fd00c0cf03033032
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3622t⟩
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  decide +kernel
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 7695492477
noncomputable def c3623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc03ff03c3c033f03cfc00f3033cc00330000c0c03030cc030f0
noncomputable def c3623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c40cf103f303fcc003c43f0c3fc30330c0c030f00c3cc3033cc
noncomputable def c3623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3623tll c3623tlr
noncomputable def c3623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc8cff2303cbc0f230fc83ffd300c833fd03fc403fd03ff7c032
noncomputable def c3623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f0fcfc033c03cfc0f3ccfcec003cc3ce3033803ce03f3800cf
noncomputable def c3623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c3623trl c3623trr
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3623t⟩
theorem c3623tll_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tll.values = true := by
  decide +kernel
theorem c3623tlr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tlr.values = true := by
  decide +kernel
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3623tll c3623tlr (by decide +kernel) c3623tll_closed c3623tlr_closed
theorem c3623trl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trl.values = true := by
  decide +kernel
theorem c3623trr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trr.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c3623trl c3623trr (by decide +kernel) c3623trl_closed c3623trr_closed
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 8975492477
noncomputable def c3624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31300c4c3310cf333ff00c0303fcc03fc033f0ccfc030f0000c33030cc3c03ff0
noncomputable def c3624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f3f0fcfc003cc3ce33f3b00cf300c80ffd33ff403fd03fc4c0fd30ff4c0ce
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3624t⟩
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tl.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tr.values = true := by
  decide +kernel
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 10255492477
noncomputable def c3625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c80ff10ff3000f100ff4300c0f0303cf0000c030f003fc033cc
noncomputable def c3625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f00cfc0c3f0f0fc333ccfcec003cccce33cc8c0ce30f3b0c0f
noncomputable def c3625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3625tl c3625tr
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3625t⟩
theorem c3625tl_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tl.values = true := by
  decide +kernel
theorem c3625tr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tr.values = true := by
  decide +kernel
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3625tl c3625tr (by decide +kernel) c3625tl_closed c3625tr_closed
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 14095492477
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7bde76e51700000003281015e76e5171ef41db9bc84496001db40af79db945c015076e6f211258000a1c000a001da80002800040c000000006000001db1180000a76c5030af41db9bc8
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a24001d6dde8900075b72bd003b659a4ba0000382015003b6519ef400ed9667a2403b72b5ef7b7377a12a2403b72b4057b7377a1000003b6254002b7377a12bdedcdde840540000382
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56767105) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db93b6203b40038000), (unpackWindows 11 3 5 0xf448a893def2bde02bd125bde82bd002a00028000), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56767105) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 23055492477
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff100ff433cc0ff3000f103fc03ff0000c030f00cfc0300c
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ffc3ffccfcec00ff00ff33fc8c0ce300c8c0f230fc8c3ce
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 543492477
noncomputable def c3628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43fd3330fcc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03c33b3ce000c00ec03b0f2c0cb332cfcb30e
noncomputable def c3628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3628tl c3628tr
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3628t⟩
theorem c3628tl_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628tl.values = true := by
  decide +kernel
theorem c3628tr_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628tr.values = true := by
  decide +kernel
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3628tl c3628tr (by decide +kernel) c3628tl_closed c3628tr_closed
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 1183492477
noncomputable def c3629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf0cecf38c33c03b30e03cb0f2cfc80ce
noncomputable def c3629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3629tl c3629tr
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3629t⟩
theorem c3629tl_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tl.values = true := by
  decide +kernel
theorem c3629tr_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tr.values = true := by
  decide +kernel
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3629tl c3629tr (by decide +kernel) c3629tl_closed c3629tr_closed
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 2607492477
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c400f10cf333ff00c0303fcc03fc033f0ccfc030f0000c33030cc3c03ff0
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc03cc3fe33ffb30cf300c80ffd33ff403fd300f4c0fd30ff4c0fe
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 9007492477
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd30cf4cf3d300f400f103fc4cc3d0cf30300c0f0303cf0000c030f003fc03fcc
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cfcfc3f3c0fccc3f30cf33ff8ccfe30ff8cf32330c8c332303fb300f
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 14127492477
noncomputable def c3632tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa456001db200000003281a52876de910a8a1db7a44452876de91111580076c8000a001da81115800091ca4560002470002800040c000000006000001daf180000a76bd0300541db7a44
noncomputable def c3632tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x114880075b7a522001d6de94a00ed8de2a2803b637914a00ed8de2a22001d6dc05400003828ae40000e0914880edbad000003b5e54a8880edbada52203b6eb405400ed8be
noncomputable def c3632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c3632tl c3632tr
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 11 3 5 0x14a5114a1514a5228a44a88d22b445602a00028000), c3632t⟩
theorem c3632tl_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tl.values = true := by
  decide +kernel
theorem c3632tr_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tr.values = true := by
  decide +kernel
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c3632tl c3632tr (by decide +kernel) c3632tl_closed c3632tr_closed
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 21807492477
noncomputable def c3633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f433cc0ff3000f103fc03ff0000c030f00cfc0300c
noncomputable def c3633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcfffccffecc0ff30ff300c8c0fe30ff40ffd33ff4c3fe
noncomputable def c3633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3633tl c3633tr
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3633t⟩
theorem c3633tl_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tl.values = true := by
  decide +kernel
theorem c3633tr_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tr.values = true := by
  decide +kernel
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3633tl c3633tr (by decide +kernel) c3633tl_closed c3633tr_closed
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 23087492477
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43fcc003c4300c000c030f003fc033cc
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff30ffccffccffe300c8c0fe30ffb303f
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 575492477
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43fd3330fcc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3fb3fe030f03e0cfb0f20ccb332cfcb33e
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 1215492477
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 1295500477
noncomputable def c3637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff133fc700f1fcf3000f103fc433ccccf3330f0000c030f00c030f3cc
noncomputable def c3637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033b000ff0ff4c0323033803fdc0ff4fff10ffc73ff1fffc4c3fd
noncomputable def c3637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c3637tl c3637tr
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3637t⟩
theorem c3637tl_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637tl.values = true := by
  decide +kernel
theorem c3637tr_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637tr.values = true := by
  decide +kernel
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c3637tl c3637tr (by decide +kernel) c3637tl_closed c3637tr_closed
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 7695500477
noncomputable def c3638tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f0f03cfc0cf30000c0c03030cc030f0
noncomputable def c3638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c400f10c3c433cc3c030f30c3fc303fcc
noncomputable def c3638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3638tll c3638tlr
noncomputable def c3638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f00cfc0f3ccfce30338c3cec003fc3f2f00cbc0f20fff403fd0cff40ffd300cbcff2
noncomputable def c3638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3638tl c3638tr
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3638t⟩
theorem c3638tll_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tll.values = true := by
  decide +kernel
theorem c3638tlr_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tlr.values = true := by
  decide +kernel
theorem c3638tl_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3638tll c3638tlr (by decide +kernel) c3638tll_closed c3638tlr_closed
theorem c3638tr_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tr.values = true := by
  decide +kernel
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3638tl c3638tr (by decide +kernel) c3638tl_closed c3638tr_closed
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 10255500477
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003c03fd300c8c0ce0cf3000f1000c030f00c0300ff1
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 15375500477
noncomputable def c3640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff1003c7f3cc0c0c700f1ccf30300c0cf3030f0000c0f030cc3c0f3cc
noncomputable def c3640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b003f300c8c3fdf0ff4c0ce00ff430fdcc3f4fff10ffc73ff1fffc703fd
noncomputable def c3640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c3640tl c3640tr
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3640t⟩
theorem c3640tl_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tl.values = true := by
  decide +kernel
theorem c3640tr_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tr.values = true := by
  decide +kernel
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c3640tl c3640tr (by decide +kernel) c3640tl_closed c3640tr_closed
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 21775500477
noncomputable def c3641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c4f3ccfcf3000f10c033300c000c030f0cc3c033cc
noncomputable def c3641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cec00ffc3fd300c8c0cefffc403fd0ffc73ff13ffc4c3fd
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3641t⟩
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tl.values = true := by
  decide +kernel
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tr.values = true := by
  decide +kernel
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 23055500477
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff43fcc003c40ff10ffc0300c000c030f00cfc033cc
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff003fc03ff03ff30338c3ce303c8c3f233fc8cfce
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 543500477
noncomputable def c3643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff40323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f0cecf38003003b00ecccb0f2cfcb30e
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3643t⟩
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tl.values = true := by
  decide +kernel
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tr.values = true := by
  decide +kernel
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 1183500477
noncomputable def c3644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf0cecf38c33c03b30e03cb0f2cfc80ce
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3644t⟩
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tl.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tr.values = true := by
  decide +kernel
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 3887500477
noncomputable def c3645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc7f3cc003c40ff10c03033cc000c030f0cc3c0f3cc
noncomputable def c3645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f300c8c0fef03f8c3fd3ffc7fff100ff7c3fd
noncomputable def c3645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3645tl c3645tr
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3645t⟩
theorem c3645tl_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645tl.values = true := by
  decide +kernel
theorem c3645tr_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645tr.values = true := by
  decide +kernel
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 2) c3645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3645tl c3645tr (by decide +kernel) c3645tl_closed c3645tr_closed
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 9007500477
noncomputable def c3646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc30300c3c030f3f0000c030f03c3c0fff0
noncomputable def c3646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf40ff1300f430f10cf303fcc003c43cf1
noncomputable def c3646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c3646tll c3646tlr
noncomputable def c3646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f30cfccf3ccffe303f8c3fecc03fc3f2f00cbc0f20fff403fd0cff40ffd300cbcff2
noncomputable def c3646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c3646tl c3646tr
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3646t⟩
theorem c3646tll_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tll.values = true := by
  decide +kernel
theorem c3646tlr_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tlr.values = true := by
  decide +kernel
theorem c3646tl_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c3646tll c3646tlr (by decide +kernel) c3646tll_closed c3646tlr_closed
theorem c3646tr_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646tr.values = true := by
  decide +kernel
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 2) c3646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c3646tl c3646tr (by decide +kernel) c3646tl_closed c3646tr_closed
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 14127500477
noncomputable def c3647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc4f3ccfcf3000f1cc3c0300c000c0f0300c3c033cc
noncomputable def c3647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fecc0ffc3fd300c8c0fecc3f403fd3ffc7fff10c3f4c3fd
noncomputable def c3647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3647tl c3647tr
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3647t⟩
theorem c3647tl_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647tl.values = true := by
  decide +kernel
theorem c3647tr_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647tr.values = true := by
  decide +kernel
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3647tl c3647tr (by decide +kernel) c3647tl_closed c3647tr_closed
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 15407500477
noncomputable def c3648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff30f031fcf303fcc3ff30300c0cf3030f0000c3f030cc3c0f3cc
noncomputable def c3648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd00ff430fdcc3f4f0fd3ffc7fff103fc43ff1cffc4f03d
noncomputable def c3648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3648tll c3648tlr
noncomputable def c3648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffd3fff4cffdf3ff43ffd3cff7f3fdf0ff433fdccff40ffd
noncomputable def c3648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcffffcffecc0ff30ff30ffbc3fe300c8c0fef03f8cffe
noncomputable def c3648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c3648trl c3648trr
noncomputable def c3648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3648tl c3648tr
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3648t⟩
theorem c3648tll_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tll.values = true := by
  decide +kernel
theorem c3648tlr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tlr.values = true := by
  decide +kernel
theorem c3648tl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3648tll c3648tlr (by decide +kernel) c3648tll_closed c3648tlr_closed
theorem c3648trl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trl.values = true := by
  decide +kernel
theorem c3648trr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trr.values = true := by
  decide +kernel
theorem c3648tr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c3648trl c3648trr (by decide +kernel) c3648trl_closed c3648trr_closed
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3648tl c3648tr (by decide +kernel) c3648tl_closed c3648tr_closed
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 23087500477
noncomputable def c3649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc03fd300c8c0fe0cf3000f1000c030f00c0300ff1
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3649t⟩
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 2) c3649t.values = true := by
  decide +kernel
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 575500477
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecccb0f2cfcb33e
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 1215500477
noncomputable def c3651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c3651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3651tl c3651tr
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3651t⟩
theorem c3651tl_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tl.values = true := by
  decide +kernel
theorem c3651tr_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tr.values = true := by
  decide +kernel
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3651tl c3651tr (by decide +kernel) c3651tl_closed c3651tr_closed
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 2575508477
noncomputable def c3652tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff033fc0c3f0f0fc00ff0cc3c003f0000c030300c3c303f0
noncomputable def c3652tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc3f3333cc3cf33f3ccfffc0300c0ffc33ff03ffc033cc
noncomputable def c3652tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c3652tlll c3652tllr
noncomputable def c3652tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff133fc400f1c03c40ff13ff33ffccf3f303fcccff300031
noncomputable def c3652tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fdf0ff700fd00ff703fdfffc4003d0ffc73ff13ffc400fd
noncomputable def c3652tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c3652tlrl c3652tlrr
noncomputable def c3652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c3652tll c3652tlr
noncomputable def c3652trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f200fcbfffd300c800f20fff73ffdc3ff4cffdf3ff4fffd
noncomputable def c3652trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff2303383ff2cffc8fff2c3fc8cff230fcbc3f203fcbcff2
noncomputable def c3652trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c3652trll c3652trlr
noncomputable def c3652trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce3ff38cfcef3f383fcef0f380fce00f3b03ce30f3b0fce
noncomputable def c3652trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3fc3cf03f3f0fcf00f3f03cfc003c00cfc033cc3cf
noncomputable def c3652trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c3652trrl c3652trrr
noncomputable def c3652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c3652trl c3652trr
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3652t⟩
theorem c3652tlll_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tlll.values = true := by
  decide +kernel
theorem c3652tllr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tllr.values = true := by
  decide +kernel
theorem c3652tll_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c3652tlll c3652tllr (by decide +kernel) c3652tlll_closed c3652tllr_closed
theorem c3652tlrl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tlrl.values = true := by
  decide +kernel
theorem c3652tlrr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tlrr.values = true := by
  decide +kernel
theorem c3652tlr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c3652tlrl c3652tlrr (by decide +kernel) c3652tlrl_closed c3652tlrr_closed
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c3652tll c3652tlr (by decide +kernel) c3652tll_closed c3652tlr_closed
theorem c3652trll_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trll.values = true := by
  decide +kernel
theorem c3652trlr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trlr.values = true := by
  decide +kernel
theorem c3652trl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c3652trll c3652trlr (by decide +kernel) c3652trll_closed c3652trlr_closed
theorem c3652trrl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trrl.values = true := by
  decide +kernel
theorem c3652trrr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trrr.values = true := by
  decide +kernel
theorem c3652trr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c3652trrl c3652trrr (by decide +kernel) c3652trrl_closed c3652trrr_closed
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c3652trl c3652trr (by decide +kernel) c3652trl_closed c3652trr_closed
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 7695508477
noncomputable def c3653tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc0f3f003fc0cf300c3c0c330000c0c03003cc0f0f0
noncomputable def c3653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf10f3c43fcc003c430f10fc30ff0c3c030330c3cc3033cc
noncomputable def c3653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3653tll c3653tlr
noncomputable def c3653trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f203fc8c0f2f03c8c3f20fff4c03200ff433fd03ff7c032
noncomputable def c3653trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfc3f3f00cf00f3f03cf03f38cfcef3fc8c0ce30f3b000f
noncomputable def c3653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c3653trl c3653trr
noncomputable def c3653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3653tl c3653tr
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3653t⟩
theorem c3653tll_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tll.values = true := by
  decide +kernel
theorem c3653tlr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tlr.values = true := by
  decide +kernel
theorem c3653tl_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3653tll c3653tlr (by decide +kernel) c3653tll_closed c3653tlr_closed
theorem c3653trl_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653trl.values = true := by
  decide +kernel
theorem c3653trr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653trr.values = true := by
  decide +kernel
theorem c3653tr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c3653trl c3653trr (by decide +kernel) c3653trl_closed c3653trr_closed
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3653tl c3653tr (by decide +kernel) c3653tl_closed c3653tr_closed
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 8975508477
noncomputable def c3654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0300ff00ffc33ff0cc3c033f0000c330300c3c333f0
noncomputable def c3654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff103cc4cf31003c4033103f303fcc300c4c331
noncomputable def c3654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c3654tll c3654tlr
noncomputable def c3654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf380ff20ffc8c0ce33ff4c03200ff4c3fd03ff433f2
noncomputable def c3654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcf00f3f03cf03f3c00cf03f38cfcec003f00cf
noncomputable def c3654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c3654trl c3654trr
noncomputable def c3654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3654tl c3654tr
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3654t⟩
theorem c3654tll_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654tll.values = true := by
  decide +kernel
theorem c3654tlr_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654tlr.values = true := by
  decide +kernel
theorem c3654tl_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c3654tll c3654tlr (by decide +kernel) c3654tll_closed c3654tlr_closed
theorem c3654trl_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654trl.values = true := by
  decide +kernel
theorem c3654trr_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654trr.values = true := by
  decide +kernel
theorem c3654tr_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c3654trl c3654trr (by decide +kernel) c3654trl_closed c3654trr_closed
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 2) c3654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3654tl c3654tr (by decide +kernel) c3654tl_closed c3654tr_closed
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 10255508477
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8c33200ff400f103fc4c0320cf30300c0f0303cf0000c030f003fc03fcc
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cfc3f3f00cfc0c3f0f0fc333ccfcec003cccce03fc8c0ce30f3b0c0f
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 15375508477
noncomputable def c3656tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffc0cff0f3fc03ff0cc3c00ff0000c0f0300c3c30ff0
noncomputable def c3656tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff330fcc33f33cfcc3cf33f3cc0c03033ccccf300fcc
noncomputable def c3656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3656tlll c3656tllr
noncomputable def c3656tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc70ff133fc7cff1003c700f13ff33ffcc0c0c40ff1
noncomputable def c3656tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff4c3fdf0ff433fdcc3f403fdfffc4303d0c3f703fd
noncomputable def c3656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3656tlrl c3656tlrr
noncomputable def c3656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c3656tll c3656tlr
noncomputable def c3656trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff233fcbfffd300c80ff20fff73ffdc3ff4cffdf3ff4fffd
noncomputable def c3656trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f38c0cef033803cefffc800ce0ffcb3ff23ffcb00ce
noncomputable def c3656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c3656trll c3656trlr
noncomputable def c3656trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fce3ff3bffce33f3bcfcef0f380fcec3f383fce
noncomputable def c3656trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff003ff00ff00fffc3ff
noncomputable def c3656trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c3656trrl c3656trrr
noncomputable def c3656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c3656trl c3656trr
noncomputable def c3656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3656tl c3656tr
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3656t⟩
theorem c3656tlll_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tlll.values = true := by
  decide +kernel
theorem c3656tllr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tllr.values = true := by
  decide +kernel
theorem c3656tll_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3656tlll c3656tllr (by decide +kernel) c3656tlll_closed c3656tllr_closed
theorem c3656tlrl_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tlrl.values = true := by
  decide +kernel
theorem c3656tlrr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tlrr.values = true := by
  decide +kernel
theorem c3656tlr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3656tlrl c3656tlrr (by decide +kernel) c3656tlrl_closed c3656tlrr_closed
theorem c3656tl_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c3656tll c3656tlr (by decide +kernel) c3656tll_closed c3656tlr_closed
theorem c3656trll_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trll.values = true := by
  decide +kernel
theorem c3656trlr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trlr.values = true := by
  decide +kernel
theorem c3656trl_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c3656trll c3656trlr (by decide +kernel) c3656trll_closed c3656trlr_closed
theorem c3656trrl_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trrl.values = true := by
  decide +kernel
theorem c3656trrr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trrr.values = true := by
  decide +kernel
theorem c3656trr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c3656trrl c3656trrr (by decide +kernel) c3656trrl_closed c3656trrr_closed
theorem c3656tr_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c3656trl c3656trr (by decide +kernel) c3656trl_closed c3656trr_closed
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 2) c3656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3656tl c3656tr (by decide +kernel) c3656tl_closed c3656tr_closed
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 21775508477
noncomputable def c3657tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150d9be1b110d80ede54843603b79537cd8000e64000ad99d03000280076a0000000006000003667180000a0001030a8d80ede54
noncomputable def c3657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x541db5dd9000003b66551be0019da986f800676a400000032814420d9be1b2108366f86cdf36001dbc00004ce3281
noncomputable def c3657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723759069292) c3657tll c3657tlr
noncomputable def c3657trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x86f8001d4d80001db3382015076cec791be000753686f803b67b40540000382442076d77661081db5dd946f803b67b79be0000382
noncomputable def c3657trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x210b00edacfdf14000327ca8b00edacf442c03b6b3d10d9db37f2442076cecfa1081db3b3e2a3676cdfca10d9db37f2
noncomputable def c3657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723733134142) c3657trl c3657trr
noncomputable def c3657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723733143001) c3657tl c3657tr
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db301dad99c0038000), (unpackWindows 12 3 5 0x86f88df37cdc21b4436546e10822102a2002a00028000), c3657t⟩
theorem c3657tll_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tll.values = true := by
  decide +kernel
theorem c3657tlr_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tlr.values = true := by
  decide +kernel
theorem c3657tl_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723759069292) c3657tll c3657tlr (by decide +kernel) c3657tll_closed c3657tlr_closed
theorem c3657trl_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657trl.values = true := by
  decide +kernel
theorem c3657trr_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657trr.values = true := by
  decide +kernel
theorem c3657tr_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723733134142) c3657trl c3657trr (by decide +kernel) c3657trl_closed c3657trr_closed
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723733143001) c3657tl c3657tr (by decide +kernel) c3657tl_closed c3657tr_closed
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 23055508477
noncomputable def c3658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff40ffd0ff3000f103fc43ff00c03033f0000c030f003fc033cc
noncomputable def c3658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ffc3ffccfcec00ff00ff33fc8c0ce303c8c3f203fc8c3ce
noncomputable def c3658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3658tl c3658tr
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3658t⟩
theorem c3658tl_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658tl.values = true := by
  decide +kernel
theorem c3658tr_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658tr.values = true := by
  decide +kernel
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3658tl c3658tr (by decide +kernel) c3658tl_closed c3658tr_closed
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
