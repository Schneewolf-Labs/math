import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c912M : Machine 4 := unpackMachine4 878671277
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cfff20fcb3f23fcb03e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 942567277
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333fcbff2c0fb0f10fcbccc00c0ccc03c73f2
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 1070567277
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ec3c7ccc03c70cc00c00cc33303f2
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1134575277
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff2c0fb3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1134583277
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1134591277
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ec3370f10337ccc00c0ccc03c43f2
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 1134615277
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400f1033c4c0cd0fcc030cc000c003300ccc03ccc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf30f3cf3cf33f330cf8cf3e33f3403f2300fb3033
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 1134631277
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f1303343ff0000c0f0f00cfc030cc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf30330cfccc03e0ccc80f3200fc80f3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 1134639277
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80ccd30f34cfcd003c40cf1000c030cc0f330c0cd
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf30f3cf3cf33f300ccc333330cf8cf3ecc0cc3f33
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 1134655277
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff2c0fb3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 1134671277
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0cccf3330f1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cf03ecfc8ff2ffc8c3e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 1134711277
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30ccff20fcb3f2ffcb0f103f7ccc00c0ccc03c70fd
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 11438567277
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c33c0fbff200f80fecfcb0f10fcbccc00c0ccc03c4ff2
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 16558567277
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfcbc3100c0cccf3300f1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330fccfec0f80fec3fbcfe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 19118567277
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffcfe03fb0fe33f8c33
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 21678567277
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c4ccc00c00ccc333ccc
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cf03e3fcbff200f80fe
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 24238567277
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3f03fbff2c0fb0fecfcb0f10fcbccc00c0ccc03c4ff2
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 25518567277
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffb0fe0ffb03e3fcbff203f83f203c70f13f300303333cccff333f2
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ff30fcff3ffcc3f3fff8c33cfcc0ff
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 5102567277
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0fbff200f8c33cfcb0f10fcbccc00c0ccc03c4ff2
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 6382567277
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c4fcc00c0cccf333fcc
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf0fe3fcbff2c0fb3fe
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff3ffcc3f3c3cccf3f3cf3f3
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cccf303c0cfc33c3cf
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 12782567277
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f23f33fcc00c0cccf3300f1
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033ccfb0fecff8c33
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fff3003f00f0fcf3f3c3cccf3f3ccff3
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcc3cf0ffc3cccf
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 17902567277
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3330fbc3e30cc0ff
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 19182567277
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3f30cfc3330fc0ff
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 24302567277
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03e3fcbff230cf0f10fcbccc00c0ccc03c73f2
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 25582567277
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec3f8ff20fcb3f2ffcbfcc03c7ccc00c0ccc3f330f1
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc3fccffcfffff330ff3f330cc3f33fcc0ff
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 117039277
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c3fb3fe0fc83f10f3703e3f30ff03330cf000c00f00fc00f1
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 181039277
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f03e0f343f2c3f8fcc03c4ff000c0cf033303f1
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 245039277
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03f2300f800f1000c030f00c33003cd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 437039277
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f33e0fcb03ec3f8fcc03c4ff000c0cf033303cd
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 501039277
noncomputable def c941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d000c40c31003c430cccffc0300c0f0303ccc
noncomputable def c941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c941tll c941tlr
noncomputable def c941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2330c8c33233cc8cfcd3333403cd30f34c032
noncomputable def c941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c330303c0ccf3e300f8cc3e30cf80003
noncomputable def c941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c941trl c941trr
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c941t⟩
theorem c941tll_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tll.values = true := by
  decide +kernel
theorem c941tlr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tlr.values = true := by
  decide +kernel
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c941tll c941tlr (by decide +kernel) c941tll_closed c941tlr_closed
theorem c941trl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trl.values = true := by
  decide +kernel
theorem c941trr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trr.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c941trl c941trr (by decide +kernel) c941trl_closed c941trr_closed
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 565039277
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0fecffb03e0f340320fcb33e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 629039277
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303c3fb03eccfb3fe0f34fcc03c4ff000c0cf033303f2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 757039277
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83330fcb03ec3f8fcc03c4ff000c0cf033303cd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 821039277
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4ff000c0cf00fc0ccc
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fecffb03e3fc43cd0fcb0fe
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1077039277
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c3fb3fec0f83cd0fcb33e03c4ccc3f30cf000c00f03fc03f1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1141039277
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0ccf33e0fcb03ec3f8fcc03c4ff000c0cf033303cd
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1205039277
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf303fcccff333ccc0c33330cc0f33033cc
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff200fc8c3f203fc8cfcd00f34c3cd03f340cf2
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3333ff80f330fcccccfe33cf8c0fe033f8c3fe
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1269039277
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3c3fb03eccfb3fe0f34fcc03c4ff000c0cf033303f2
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 117119277
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc0f30fcc0fc0ff000c00f033c00cc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3f83fecffb03e0ff43f200f80fe
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 181119277
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0f0f03e0ff43f2c3f8fcc03c4ff000c0cf033300fd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 245119277
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fecff80fe0fcb03ec3f83f13f300f13fc003033c03f033303fd
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 437119277
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83c3ccf83f2c0fb0fe03c4ccc3f30cf000c03303fc03fd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 501119277
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cccc333ff0ccfc03ff0cc0303cf0cf3c030f0000c33030cc3c033f0
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d03cf400f100cc40f3100cf73cccccf3330cccfc3030cc0f3333fcc
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff2300f803f2033c8ccf230fc8cffd300c8c3fd303f403fd03ff4c0f2
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f33c3cf30c33c303f0ccffe0330cccfe33cf8c0fe30ff83cc3
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 565119277
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0f0f03e0cc83f2c3f8fcc03c4ff000c0cf033303fd
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 629119277
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303c3fb03eccfb3fe0ff4fcc03c4ff000c0cf033303f2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 757119277
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 885119277
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4ff000c0cf00fc0ccc
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fe0fcb03e03f8cfe
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1077119277
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f83fd0fcb0fe03c4ccc3f303f000c0cf03fc03f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1141119277
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0ff43f2c3f8fcc03c4ff000c0cf033303f1
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1205119277
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1269119277
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30fcb03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 56167277
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3fe0fcb03ec3f8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 2619399277
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33403103c70f1f030ccc00c0c303033ccc
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cff2ffcb03ef3c83f203cb0f233cb3f2
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 15419399277
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c30f030c31
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 123439277
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccccfc3c0c33330f000c0c3003c03f0
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f1ff300f1c3c73f1
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff2ffc83f2c0c8cf2f3cb3f2
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fffe0ffb3fe3ff8303
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 187439277
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103370cd3333ccc00c0c30f0300f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033fcbff2f3c83f2cfcb03e
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 251439277
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2c3c40cdc334cccf330c0c00c0c30f0300f1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f03e0c0f303cfc8ff233cbcf20fcbff2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 443439277
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3cb2000e34012c80718d001d71a32c900038e8c92c000f1a324b0003d18371400011a32470000468c180000000006017638000180000e000dc500758000b24
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xebb0003a1d01e401c699576cc6318d00000000ca0400051832815db238c634012cc6318d05db201c634012c8e318d03cb238c6340f2cc6318d0
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042737993936) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e401d32c80090e34cb20000c194e08077000048e01dd1a31238ebb4631a653aec0000e080094631a6501e438c6994ebb0e31a6501e518c69940000065382
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x75807465b01d718d196c0038e3464b000118d192c003c63464b3aed18d32c800380095ba3aec38d32c80094634cb201e518d32c8003d1895ba
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32495586482) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430802533) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a0e3400e918c471880718d19460c0018000), (unpackWindows 6 3 5 0xebb00f2002403ac0038000), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042737993936) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32495586482) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430802533) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 571439277
noncomputable def c970tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0cfc0303c0ccc0333ff00c030f00ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c970tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccccf330fcccfc33330cc3c3303cccffc333f0c3fc30f30cff033330cfcc3030cc
noncomputable def c970tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c970tlll c970tllr
noncomputable def c970tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd30f37c3cd33334c0cdf0337cccdfff333fcc3ff33f3ccccf30f3cc0ff3000f1
noncomputable def c970tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2cc3c8f0f2f03c800f2303c830f233cc8c332f0cc8cc32300cbc032f30cbcf32
noncomputable def c970tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c970tlrl c970tlrr
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c970tll c970tlr
noncomputable def c970trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff203fc8cff23cfc833f2ccfcbf3f230fcbfcf200fcb3cf2f33c83cf23f3cbc3f2
noncomputable def c970trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3e30cfbc33e3f0f83c3ecf0fbfc3e330fbc03e030fbfff2cffc8fff2300fbcc3e
noncomputable def c970trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c970trll c970trlr
noncomputable def c970trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fe0cffb33fe30ffbccfe00ffbc3fefc3fb30fe3c3fbc0fe003f8c0fe0c3f8ccfe
noncomputable def c970trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03cfc0cff03fcc0f33033cc0c3f03ffffb3ffe3fffbcffe03ff8cffe0fff83303
noncomputable def c970trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c970trrl c970trrr
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c970t⟩
theorem c970tlll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlll.values = true := by
  decide +kernel
theorem c970tllr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tllr.values = true := by
  decide +kernel
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c970tlll c970tllr (by decide +kernel) c970tlll_closed c970tllr_closed
theorem c970tlrl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlrl.values = true := by
  decide +kernel
theorem c970tlrr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlrr.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c970tlrl c970tlrr (by decide +kernel) c970tlrl_closed c970tlrr_closed
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trll.values = true := by
  decide +kernel
theorem c970trlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trlr.values = true := by
  decide +kernel
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c970trll c970trlr (by decide +kernel) c970trll_closed c970trlr_closed
theorem c970trrl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trrl.values = true := by
  decide +kernel
theorem c970trrr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trrr.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c970trrl c970trrr (by decide +kernel) c970trrl_closed c970trrr_closed
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 827439277
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c80cdc334ff133c7cf1ffc40f13f33fcc333003030c3c0cf3330f1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33fffb3fe3ff8333c3fbff2c0fb3f2f3c83f23fc83fe
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 891439277
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103370cd3333ccc00c0c30f0300f1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333fcbff2f3c83f2cfcb03e
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1083439277
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333330c3cc30f00c000c33030cc030330c
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8c0cdf03373ccc33333cccc0f33000f1
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8ccf2f33cb30f2303cbc0f20c3c80cf2
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccc3333ccccf033e00fc8c03e00cf8c33e
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1211439277
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83cdcf37032c3c40cd3f33fcc03c70cd
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c974tll c974tlr
noncomputable def c974trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff2c0fb33e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c974trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cff8ffe33fbcfe0ffbffe
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974trl.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974trr.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 2619479277
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4ccc00c0c30f033ccc
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcbff2c0f83f2c0c8cf2f3cb3f2
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 15419479277
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8cf203f40f1c3c70fdff33ccc3f33c0c00c0c303333c31
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe30ff3fef3f83fe3ffb03ec3f8ff20fcb3f2ffc8cfe
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 123519277
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdc0cb0f1f3300f103f40ccc330c0c00c0c30f030ccc
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c300fb03ecf0f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 187519277
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc33fcbff2f3c83f2cfcb03e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 251519277
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303233cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3ffcb03e0fcb3f23fc80fe
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 443519277
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c430cc0fc333f0ccc3330f0c33c30f00c000c3303003c33cf0c
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf0cf3c3f0fc8c03e0cf0c03f2c0fc830f2f03f7c032cc3c8c3f2
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 571519277
noncomputable def c981tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccffc3030cccc333f00c000c330303c030ff0c
noncomputable def c981tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccccf30f3ccfcf33fccc0f3333ccc3f33033cc
noncomputable def c981tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c981tlll c981tllr
noncomputable def c981tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f20c3cb30f23c3cbc0fd3ff33ffcc003c7c032
noncomputable def c981tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f20cfcb33f23cfc803f2cf3c8fcf2ff3cbc3f2
noncomputable def c981tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c981tlrl c981tlrr
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c981tll c981tlr
noncomputable def c981trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3e300fbc03e33cf8fff2f3fc83ff2cffcbfff2
noncomputable def c981trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfe033f8ccfef33f8c0fecfcf8ff3effcfbc0fe
noncomputable def c981trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c981trll c981trlr
noncomputable def c981trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe0cffb33fe3cff8c3fe3f3fbfcfe00ffbc3fe
noncomputable def c981trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffffe3cf0f3ffe33ffbcffe0fff8fffe
noncomputable def c981trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c981trrl c981trrr
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212222) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c981t⟩
theorem c981tlll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlll.values = true := by
  decide +kernel
theorem c981tllr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tllr.values = true := by
  decide +kernel
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c981tlll c981tllr (by decide +kernel) c981tlll_closed c981tllr_closed
theorem c981tlrl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlrl.values = true := by
  decide +kernel
theorem c981tlrr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlrr.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c981tlrl c981tlrr (by decide +kernel) c981tlrl_closed c981tlrr_closed
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trll.values = true := by
  decide +kernel
theorem c981trlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trlr.values = true := by
  decide +kernel
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c981trll c981trlr (by decide +kernel) c981trll_closed c981trlr_closed
theorem c981trrl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trrl.values = true := by
  decide +kernel
theorem c981trrr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trrr.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c981trrl c981trrr (by decide +kernel) c981trrl_closed c981trrr_closed
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212222) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 763519277
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33fcbff2f3c83f2cfcb03e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 891519277
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf2c3f70f103f7032ff33ccc3f33c0c00c0c3033300f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ff8cfef3fb03e3fcbff2c3fb3fe
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1083519277
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2f03f7c032fff303fcc3ff3000f13cf3030ccfc330f00c000c33030fc033f3cc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f330ffbc03ef03fbc3fefffc83ff23ffc8f3f2fc3c803f2fcfc8c03e
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1211519277
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2c3f70f103f7032ff33ccc3f33c0c00c0c3033300f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcf0fe0ffbff2cfc8ff2c0fb3fe
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 126615277
noncomputable def c986tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8904000d870d0885000361c3400740000070d1729760f60f2841c5d83d83ca0841000361c345ca5c00d83ca1071700000a0c0001c000348510707000003000000000000c017287000003005ca5c00002831071700360f28
noncomputable def c986tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2183df71b0002260f7dc6c00840f60f715002100d83dc5402240360f715008903d83dc545ca5d83d828f1729700360a3c41c5c00d828f0885060f61c342104183d870d2241060f61c348a14183d870d1071760f60a3c
noncomputable def c986tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 607274019462196) c986tlll c986tllr
noncomputable def c986tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2284f60f49f000000000c50102284360f49f2285060f60f7000884360f49f002213d83d27c8904183d83dc001d060f60f702104183d83dc0885000360f702104000d83dc2241000360f708a14000d83dc0885060f60f70
noncomputable def c986tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x8903d83df4100884f60f7d0400073d83df4100884360f7d0408a10d83df4100840f60f7d0400070d83df4100840360f7d05041c0000d81d7172800036074741c0000d81d850700003607408900d83df41
noncomputable def c986tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182287002032157) c986tlrl c986tlrr
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1992868368240) c986tll c986tlr
noncomputable def c986trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d07000001c080000003147022972800001c09041c3d83d85d85070f60f6175c5ca0000070271728f60f6176141c0d83d85d29728f60f6174741c0d83d85d29728360f6175c5ca0d83d85d41070360f6174741c3d83d85d
noncomputable def c986trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7172800035d89041c0000d7620008983df850a241c60f60d3e0002183df8508a5ca0000d7628a14983d834fa241c00360d3e2214983d834fa285200360d3e0000183df6c78885200360d3e2107000d834f8841c60f60d3e
noncomputable def c986trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001454763278) c986trll c986trlr
noncomputable def c986trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2183df6e18002260f7db8600870f60f55f8021c0d83d57e02270360f55f8089c3d83d57e41070f60f5d88a5ca3d83d76271728f60f5d89041c0d83d76229728360f5d89c5ca0d83d76285070360f5d8a141c3d83d762
noncomputable def c986trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2260f5507300000f7db8a2c08903d83507302240360d41cc02103d8350730002183d541cc02213d83504b02284f60d412c02210d83504b00000f7db888c00070003504b02284360d412c02100d835073
noncomputable def c986trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1039583235) c986trrl c986trrr
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585060445116258) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9488614809409) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x183df60f6000d83d83c360f0000c0000), (unpackWindows 20 3 6 0x8808a100886141c41070741c41c5d729702242285022142241021040021000741c5ca2972800080001c0000), c986t⟩
theorem c986tlll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlll.values = true := by
  decide +kernel
theorem c986tllr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tllr.values = true := by
  decide +kernel
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 607274019462196) c986tlll c986tllr (by decide +kernel) c986tlll_closed c986tllr_closed
theorem c986tlrl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlrl.values = true := by
  decide +kernel
theorem c986tlrr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlrr.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182287002032157) c986tlrl c986tlrr (by decide +kernel) c986tlrl_closed c986tlrr_closed
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1992868368240) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trll.values = true := by
  decide +kernel
theorem c986trlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trlr.values = true := by
  decide +kernel
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001454763278) c986trll c986trlr (by decide +kernel) c986trll_closed c986trlr_closed
theorem c986trrl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trrl.values = true := by
  decide +kernel
theorem c986trrr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trrr.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1039583235) c986trrl c986trrr (by decide +kernel) c986trrl_closed c986trrr_closed
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585060445116258) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9488614809409) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 126623277
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ce70ecdd64eb9c01db530ee70ecdd64ebba01da0d0eee807683473ba01da0d1ce70076d4c01dc00034b1daa800040c000e000e051da3800018000000000602a838000180ec2a000103007e8076834
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xeed000038285500000e0b5540000382739c01d9ba407700766e93b9c01d9ba7ae700766e9ec2a01d9a84eed0003b1d73b4000ec761540003b1d775c3b375900000003281d550000ec75daa80766a1
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088521297252) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfd80003ada3bb43b37359ced0ecdcd63f603b37358fd70ecdeba775c3b37ae9dd80ecdcd6739c3b37ae80770ecdeba3b9c3b37aebaed00769b601e00001639ced00769b6000e3b37aebae70ecdeba
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ae759b976b3b9d66e5dadce759b976b775c3b4ddafae70ed376b3f5c3b4ddac07759b976b3b9c3b4ddadceed9b9743ebbb66e5d0c07ed9b974373b4000eb68003800b7433bbb66e5d0dce70ed376b
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2050846898906) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b340018000), (unpackWindows 20 3 5 0xebbae774eee80fd73b47769daaf61577607ec1dd71faeeb9ce738ee700eed5510aa00038000), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088521297252) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2050846898906) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
