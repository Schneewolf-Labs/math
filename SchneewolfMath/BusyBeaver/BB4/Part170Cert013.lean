import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c913M : Machine 4 := unpackMachine4 17103365377
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3003cc30f3030cc000c00cf0303300ccc
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc803320cccb303200cc400f100fc4f032
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c913tll c913tlr
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfcc03f30cfc00c30f338c0030330c030ecffc8300ecf3c830f2cc3c83cf2ccfc830ce
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 22223365377
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc7fcc30c7c31f3303cc00c00f03330fcc
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc320ccbf320fc4ff103c4cf1f3c7ff1
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bf0e333bccef03830e3fcbff23038f0e
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffc30c3c3c00f303030f3c3
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 23503365377
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c83320fc7c32fcc8f3130c43310f3003003c0ccc3f300f1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffcf0f0c30f0f03fcc0cfcec00cf0e303830e33380c3
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1743365397
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f333bc32303b0030fc40f1c3c4ccc00c00f030c73f1
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 3023365397
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc0ec00c0f100c0ccc30c7c32
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 4303365397
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x195eca04a8a033975c2a299ce5d700000003281000a0065d70a8a001975c00000000600000032bdc00000ecaf700002e5d975c
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x114b8339cb2016e000326914b8000c9a452e00672c8a8a672cbc9000b9772e84a8a0006bc92a280cb2f24002800040e
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116193) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1500000c0c002bb2b46e016e0cbb3c805be72ecf22a280cba598a8a672e966002000656e800865d95ba2a280002598002832b46e
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54672ee5345240ce58ed149673963b01500cbb94c05465d9a2f00000cba05c0003b2e817015000668bd149001963b
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187826893571) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1188606221490) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x67390673976400ce72e065cecac1958000), (unpackWindows 4 3 5 0x2a2802a00028000), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116193) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187826893571) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1188606221490) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 5583365397
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c8f3103c7c3230c4fcc00c4ccc00c00cc0f30331
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c30c3f0c3cc0c0c30f0cf0ec00fff2f3c8ff23038303
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 8143365397
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8c3100c0ccc3f30f31
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f003ffc8c0e3c3b303
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 9423365397
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc8f3103c4c323f3003100c00cc3330c31
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303c30f3c33c3b003f3cbff23038303
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 10703365397
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c3230c4fcc00c40cc00c00f03330f31
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f0c3cf0c30f0c0cfcec00cf0effc8c0e333b303
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 11983365397
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323cc8f3103c4c323f3003100c00cc3330c31
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c30c3c303cc0f0c33c38003f3cbff2303b003
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 15823365397
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff03bc32303b00333c7c3103c7ccc00c0ccc30c7cf1
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 17103365397
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8f323cc40f130c8fcc00c4ccc00c00cc0f30c31
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0c33f0c0f303c30cc0e3c38ff233cbcf2ffcb003
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 22223365397
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8c3100c0ccc3f30f31
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c3cf0f003ffc8c0e3c3b303
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 23503365397
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fcc00c4ccc00c03f003303cc
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbc3203c43f130c8f32
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c927tll c927tlr
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fc30f3c30cfc3033f3b0033c38ff2ffc8c0e333b303
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 24783365397
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323cc80f10cc4f3130c8fcc00c4ccc00c00cc0f30c31
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c30cfc0c30c0f303c30cc0e3c38ff233cbcf2ffcb003
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 463413437
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc30c7cfc3cf3f3c33f0ffc
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff37ccdfcc40f133343cd
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 463429437
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf31fcc7c31fff0c310cc7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3bf0ec00fcf2303bc323337ccd33c830e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 463493437
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc323038cfdf0c40f1f3f7ffc0ff0ffc33f0030f0c3c3cf3f0c31
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 11983365497
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc00cc0e000c00f30c8c3103c4cfc00c00fc00c7c32
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23503365497
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0ef0c8cf20fc8c3103c4cfc00c03f00ff03f1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ffc0ffc3f0f38fcec00c0ff
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 24783365497
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3303b003f0fccf203c7c3230c403033f03fc0cc4ff2
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 4303365537
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a03e6aa4aa700f9ab153aa03e6aa40004623281000a0022aa5d5a80f9aa9000a005e352b550007cc85398001f32000002f1894000000006000005e311807554001f3200000003281
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5502f17475398000257dd55000091fad6a001d5980550000403ad54000247caa7001764653aa001d598002de3150e73240000e08002800050e016a0002e89d5a8007566
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931583615874) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1705e378c40038000), (unpackWindows 10 3 5 0x2b5abab553aa55394e656aa755402a80028000), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931583615874) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 5583365537
noncomputable def c936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e8500136dc2a14004db7228500136dcba1409b6aa0a85026daa88a1409b6aa000280136c4bc5009b6aa0b14026daa88c5009b6aa0000026d694000000006000004dad180015009b6aa1174026daa8
noncomputable def c936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23144db5ba9015136d6ea4b144db5ba98a2f36d6285178cdb58a12a2f36d6286e8bcdb58a18c6336d6284058cdb58a12c6336d628400280068a10000000ca0400035a3281000b36d6286f18cdb58a1
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803557596) c936tll c936tlr
noncomputable def c936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1178826d4568c6209b515af18826d456016209b51590ab800099a52ae0002668b18826d456000b36b50390a50006bb9000a000103a2850006bb945d136d6ea4a850006bb9ba14001aee4058800099a
noncomputable def c936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba140001d3d0a5000074f2a14004d4def14001353745d0004d4de285000074f2c50004d4dd4a70000303015009b54dc05400003038a2e09b515ae8b826d456429c0000c0e3140013537
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724644058198) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235265600425) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2609b66d68000), (unpackWindows 19 3 5 0x1745e28b951745e378c631896310162852ae85450a2a148ba2f1446282c5002a00028000), c936t⟩
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tll.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlr.values = true := by
  decide +kernel
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803557596) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trl.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trr.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724644058198) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235265600425) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 9423365537
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c4f3103c43fc00c03f033f0ffc
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc00f00fc33cccef3cbff23038fce
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 10703365537
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c80f10fc7c3230c43fc3ff00fc00c03f033f0f31
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc30f3c3cc3cfcec00cf0effc8c0e333b303
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 22223365537
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f130c7c3133c43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef338c0effc7c32f038fce
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 23503365537
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc43fc00c03f033f0c31
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfce3fc8c0e333b003
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 463413557
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cc40f10f34ffc00c033033f0c31
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 463453557
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc3230380f100c0cfc30c43fd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 463461557
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0c8c0e3ff7cfd0ff7ffdf0f7c3103c7cfc00c0cfc30c4cfd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 4303365577
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3140400050007516c01238001d45b1b6ca0001df580000000000c0000007518594859b2800077d60a58c0001df58
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x58c5800001c08048e00021b516ca5800001c09b6db0077db290001400086ca4a59b0077db2959b6c01df6ca452960077db31
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1175864577) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2966c000729f8000575184a6601238000051d8001201d4613a0000007514858015b00001d2248e6c00007488529600074c46
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x52807515a1c001200074e4729630000059dd66ca0000161f6db6c000729f8014a0000080348e500000200db6ca0000161f
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394565760699006) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x1d4610007407510001c0000), (unpackWindows 12 3 6 0x6db6d66db2966c529600048048e29631b6ca59b28014a000140000), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1175864577) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394565760699006) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 5583365577
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdecca040e500176ec4414005dbb000000032812d5176f7302b545dbdcc0000000006000005dbd9b8015176f730000280176d4
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8000b9a4414001b704002800040e00000bb5c5ab5ab7b9aa1000adee6a8405ab7b9aa12d6adee6a840e50006dc1
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115937) c945tll c945tlr
noncomputable def c945trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x540000303016b76f5198b5addbd466ad6b76f519aa8802edeaa82b60002e6800702edeaa2a200bb7aa8002ddbd44e
noncomputable def c945trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5402ed8774414000217c05402ed8772d500bb61dea88001753782a00000c0c00700175372a20005d4dc0e5000085f
noncomputable def c945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242505987) c945trl c945trr
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970718903194) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xbb7a005c1768000), (unpackWindows 13 3 5 0x56b52d6a02d6a881510001c88280e556a82d5002a00028000), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115937) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945trl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trl.values = true := by
  decide +kernel
theorem c945trr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trr.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242505987) c945trl c945trr (by decide +kernel) c945trl_closed c945trr_closed
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970718903194) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 8143365577
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f1f0cbf323ff0c3100c033033f0f31
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3033f0033038f0e0f3b303
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 9423365577
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83f13cc40f1f0c8ffc30c4cfc00c03f00ff0331
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3ce3f38c0e3fcbff2333b003
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 10703365577
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c8f32fccbc320fc4c320cc8f313ff0c3103f003003c03f033f00f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fcf0f00f033f3033f3b003333bff23038f0e0f3b0c3
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 17103365577
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec00c0f100c0cfc30c7c32
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 22223365577
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f130c7c3100c0cfcf3f00f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffcec00f03ff3383ce303bc0e3338fce
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 23503365577
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f1f0c8cf20ff0c3100c03f033f00f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3b0033038cce0f3b03f
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1743365597
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3cf3038cf23fcb00303c4c310cc4cfc00c00fc0ff3c32
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 4303365597
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cfc30c70f000c00f033f3c31
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf003f00fcf3cccef3380cef0c8c0ec33b003
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 5583365597
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3230c433103c43fc00c00fc33f0031
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c00333c8ff2303b003
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 8143365597
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cc40f1f0c8ffc00c033033f0c31
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3cf0f003ffc8c0e3c3b303
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 9423365597
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3cc0e33c8ff2c00c33103c43fc00c0cfc30c7c32
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 10703365597
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc30c4cfc00c00f003f03fc
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc3203c43f130c8332
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c957tll c957tlr
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f0f0f3c3cc3f3033f3b0033c38ff2ffc8c0e333b0c3
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 11983365597
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323cc80f10cc4f3130c8ffc00c4cfc00c00fc0ff0c31
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c30f3f0c30c0f3030f0cc0e3c38ff233cbcf2ffcb003
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 14543365597
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0ec00c0f100c0cfc30c7c32
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 23503365597
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc7c320ff0c3100c03f033f0331
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0033fc8c0e33383c3
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 24783365597
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffcc0e33c8ff2c00c33103c43fc00c0cfc30c7c32
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 463573257
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc3230380f100c030c30c4ccd
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 463573297
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbf3233343cd3f343313cc430c00c033030c40f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c33038f0ef3c8ff2ffcb003
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 463573337
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccd3f34f3100c030c30c40f1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 463573357
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80f10334ccd00c4c3100c03300c30f31
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c3ffc8c0e3ccbf32f3c8f0e
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 463573377
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323334fcd00c8f3100c030c30c40f1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 463573397
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80f10334ccd00c4c3100c03300c30f31
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0c003c00f303ffc8c0e3ccbf32f3c8f0e
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 463573437
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34f3103c4ccd3fc033c00c033033c0c31
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c3ffc8c0ef0cbf32f3c8f0e
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 463573457
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0ef337cf13337c3203c4c31f0c4f3c00c033cfcf0cf1
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 463573477
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccd0f34fcd30c4f3100c03300cf00f1
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c3ffc8c0e33cbcf23fc8f0e
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 463573497
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8ccd3f37c323cc40f100c033c30c430d
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30ccc3cf0f003ffc8c0e3c3b303
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 463573557
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccd3f34f3100c033c30c40f1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 463573597
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdf0c80f133343cd30c433100c03300cf0f31
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0f003cc0c0c3ffc8c0e33cbcf23fc8f0e
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 463589217
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf23f37c320cc80f1333433100c0c313cc43cd
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c30c38f0e3fcbff2303b003
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1743597217
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f333bc32303b003cfc70f10fc4c3100c00f003c4ccd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 8143597217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8fcdf0c80f100c0c313cc4ccd
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f003ffc8c0e3c3b303
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 20943597217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8c32f0c83cd0334ccd3f340f130c4f313fc003003c0cf000c43f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fc30f3c30cfc3033f3b0033c3bcf2ffc8c0e333b303
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 463653237
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccfdf0c8c0e0f30c3100c000c03300f1
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 463653337
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfd3ff4c3100c03300f30f31
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 463653377
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f4ffdf0c8f3100c03cc30c40f1
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 463653437
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc323038cfdf0c40f1f3f7ffc0ff0ffc33f0030f0c3c3cf3f0c31
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 463653457
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc3230380f100c03fc30c4cfd
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 8143677217
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3233f4ffdf0c8f3100c033030c40f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3cf0f003ffc8c0e3c3b303
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 20943677217
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c80f10fc4cfd3fc0c3100c0cf00fc0331
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0033fc8c0e33383c3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 8143733217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10337c323cc0c3100c0c300cc0f31
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3c03f30f3f3b0033038f0e333b303
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 8143757217
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3cbc320334c323cc8c313cc4f3000c0c3000c40f1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330fc33f00fc30c00f0c3f0030c0ccce3c380ce3f3b303
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 8143813217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc40fdf0c8c313cc4f3000c0c300fc00f1
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0ccce3038f0e3f3b0c3
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 8143837217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fcc80fdf0c8cf23cc4c310cc433000c0c303cc00f1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f3c3c03c0cfc30f003cc0c3ce3c38cce3f383c3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 11983733217
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccec00cc030037c3200c0c3103c4c0e
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 11983813217
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300f00f3038ccec00c3f100f4c3100c00f003c7c32
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 14543749217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34f032003c4c0cd00f3433f00ffc030f0000c330300f3c03031
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce3000cc03f03fc8300e03cc80cf200fc830ce
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 14543757217
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f0cf3c033f0cc3c33f300c3c03cf0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd30f340fcd33334c0cd0333403cd030343c31003c43031cffc00031030c400cd
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0030f33800030c3383c0e003380cce3fcc8f3320fcc8fc323c0c83c320ccc8300e
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfc0c3f330fcc33f000fccf030fc0c330300c0cc30303c0cc03f
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 14543821217
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c0c3030c40f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fdf0c8cce
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 20943733217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff20f37c32fcc8c313cc4cf000c03303fc00f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 20943757217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3cbc320f34c323cc80f130c4f313fc003003c0cf000c43f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffc0ff3c300fc33fcc0f0030c0ccce3c380ce3f3b0c3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 20943813217
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00c3fd03c43f13fc003033c03f030c7c32
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 20943837217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c80f10fc43fd3fc0c3100c0cf00fc0331
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3b0033038cce0f383c3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 24783733217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c3bf32f3cbff203c430d00c0c313cc7c32
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcfc3c0ff33fc30ccc33f3b003cc0f3c3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 24783813217
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c0ef0cbf32f3c80f10fc4c3100c00f03cc433d
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f0f03fccff0c3330f0033338fcecc0f3c3
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 1743845277
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32c3c40323cc4331ccc40f1c0c70cc00c700c00c000c0330c31
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf030c003c00c00e33cbcf2303b0c3
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1743845377
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3203c43313cc4032c33330c033300c00c000c0c30c31
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c0c3c30cccfc00cc0e3c38cf23ccbf32f3cb303
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1743845577
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3333cc0e0fc8ff2c00fc320cc40f10ff0030c0f00fc30c4cf2
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 3023893217
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0c3100c0c300cc0f31
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f303c30cccf3038f0ef0cbf32f3cb003
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 3023973217
noncomputable def c1004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb280000a04b960013ed0ce58004fb432ca0000281cb28005fb03eca0017ec0000000006000005faf180000a005fb0005602ebed0
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce580bf7f44b9c827dcb1ce7209f72c4b9602fdfd1000a00232c4002dd7dcb10001d78ca0400002fd79565200002e7405c827dcb1
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1004tll c1004tlr
noncomputable def c1004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce72004d9d805c8000da201720bad9d8b9c8013676650a0000e08002800060ecb2800027740580000bed2b28005d7d4002dfaf60e
noncomputable def c1004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2801b86701580bf68ff3960000a4f67d8000297feca0007817fb3e005d9d80560000403cb28001e05cb960017a2f
noncomputable def c1004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3491674289782) c1004trl c1004trr
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784025178065) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x17e801700277ebc1758000), (unpackWindows 13 3 5 0x7d9fcb3f9ce4b9c80b9fb2996519f6672c2e5802b00028000), c1004t⟩
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tll.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlr.values = true := by
  decide +kernel
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004trl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trl.values = true := by
  decide +kernel
theorem c1004trr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trr.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3491674289782) c1004trl c1004trr (by decide +kernel) c1004trl_closed c1004trr_closed
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784025178065) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 8143845257
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ec00c0f100c030c30c7c32
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 8143845277
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0cbf3203c83313cc430c00c033030c40f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0f0f3c3333f003cc0cc0e3fcbff23c3b0c3
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 8143845297
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8ff2f0cbf3233c83313cc430c00c033030c40f1
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c3cf0cccfcc0c0c33038f0ec00f0c3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 8143845337
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8f3100c030c30c40f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3c3333f3033038f0ec00f0c3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 8143845357
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc80f130cbc3200c4c3100c03300c30f31
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3c3033cccfc00f303ffc8c0e3c3b0c3
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 8143845377
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf200cbc32fcc83313cc430c00c033030c40f1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f0c3cf0cccfc00f303ffc8c0e3c380c3
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 8143845397
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc80f130cbc3200c4c3100c03300c30f31
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f0c3cf0c0cf000f003ffc8c0e3c3b303
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 8143845457
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc00cccf303bcf1f0cbc0e03c4c31f0c4f3c00c033cfcf0cf1
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 8143845477
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc8cf230c4f3100c03300cf00f1
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3c3333c3cfc00f303ffc8c0e3c3b0c3
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 8143845557
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8f3100c033c30c40f1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3c3333f3033038f0ec00f0c3
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8143845577
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0cbf3203c83313cc433c00c033030c40f1
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c3cf0cccfc00f303ffc8c0e3c3b0c3
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8143845597
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80f1f0cbf3230c433100c03300cf0f31
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f0c3cf0cccfc00f303ffc8c0e3c380c3
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 9423893217
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc80f100c0c313cc430d
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3c3333f3033038f0ec00f0c3
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 9423973217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c0ef0cbf32f3c80f10fc4c3100c00f03cc433d
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfcc3f0cf333f0c3cf0f0033338fcecc0f00f
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 10703845217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c80f1f0c833100c0c313cc4332
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c3cf0cccfcc0c0c30c38f0ec00f0c3
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 11983845217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffcbc323ccbf323cc40f100c003130c4c32
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3c30c3c0cf0c0f3033c38003c00f0c3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 14543845337
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32303b003f030c3100c000c30300f1
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 20943845237
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32303b0030f30c3100c000c03300f1
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 20943845337
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8c3100c03300f30f31
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff3c333ff3033038f0ec00f0c3
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 20943845497
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc0ec00c0f100c03fc30c7c32
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22223893217
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20f37c32fcc8f3100c033030c40f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff3c333ff3033038f0ec00f0c3
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 23503845217
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03fccffc00cc0e0f383c30fcbc3233c833100c0c3103c4ff2
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 24783845217
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff303b0030f0fc3233c833100c0c3103c4ff2
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 525765237
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00303c40300030c02
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 525765257
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30033008c0e00c403000300f1
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 525765277
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30033008c0e03c40300030002
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 525765297
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000c00200c000c03c4c02
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 525765337
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00303c40300030c02
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 525765357
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30033008c0e00c403000300f1
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 525765377
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30033008c0e03c40300030002
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 525765397
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000c00200c000c03c4c02
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 525813437
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38f02303b003033403c03c433000c0c303cc0c02
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 525829437
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38f02303b00330080f10334f3000c0c3000f0302
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 525837437
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c30c0f3033c38f02303b00300080f10334f3000c0c3000f0c02
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 525909437
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30cf0e0f08c0ec00cc0203c40fd3cc003030c033000f0f02
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 525917437
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0c30203f4c0200f003030c0f3003c4f02
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 525765457
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0f1300bc02f0f0c3100c003c30f3c31
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 525765477
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00303c403000f0c02
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 525765497
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc0e000f0030008c0200c003c03c400e
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 3085765537
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a980019f1005502cfcb02cd40b3f2c273502cfcb00154033f2c0b3500cfcb000000000600000228f18000000451e5273500cfcb0
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb67e66a405999f99a92ce667e66a673999f99a90001478ca066a600008992a980059f126a600167c40000000ca0400299f99a9
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655900428228) c1044tll c1044tlr
noncomputable def c1044trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166033d598002a28f50e53220002c880028008a2a9a9800023654c880003022ce767e66a6739d9f99a92a980022344002800050e
noncomputable def c1044trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cd400598fe735000663f015404518fcb35001663f9ce60b3d59805500004039ce6033d59805982cf5662ce60b3d598b35000663f
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771350132070) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24119318953) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2c0450167a28f019e00200030000), (unpackWindows 10 3 5 0x2739967301673530aa64e6a2cd402a80028000), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655900428228) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771350132070) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24119318953) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
