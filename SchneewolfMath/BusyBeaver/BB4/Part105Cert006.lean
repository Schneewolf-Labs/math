import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c910M : Machine 4 := unpackMachine4 21391784817
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf73c13f07fc103070c100c00f0c3c03c1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0ccc33f0cc0cec3f4c32303b0ce
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21711784817
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30c83c100f40fd0fc0ff000c00f033c00c1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ffc0cccf30338cce3f3803f
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 24719784817
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc803d00c0330030433d
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c303383ce030c03f
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 22184817
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f38f3233c8ff200f433d00c03300304c32
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 5215784817
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c00f30380ce000c03d03f40c100c00f00f04c32
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 18015784817
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d0f073c13f040c1c3040f000c3030c3c0cc1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc303cc0cf03033b0cec3f4c323038c03
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 159784817
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33830300f40300304c32
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1567784817
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030cc3200c00c100f40ce
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14367784817
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0e033830300f40fd00c0c300304c32
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 415784817
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0c0ccf23fc80ce0cf4c3200c00c100f4f32
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 479784817
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c30320033800c1000c00c0100c04003d
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 799784817
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc0cec33b333c0f7cc100f70c100c00c13304c32
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 2207784817
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f30403dc0f70c100c30300304cc1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c338333cccff33
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 15007784817
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc333f0380ce33cccfdf3f40c100c3c3000f4c32
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 1119784817
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccccf23fc80ce0cf4c3200c00c100f4f32
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 550184897
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c80fe0304030303003d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 1062184897
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe30c8ffdfff40fe00f7c0c0307cf000c0cf030303fd
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20518184997
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f80fe30c8cfdf3f4c3e00f40c10f040f000c3c3030300fd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 7718185197
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ffc0304f3c00c033030f0cfc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033cff230c8f3233c80fe
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 3951784817
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200f703dc0cb0c100c30300304cc1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03303c3fec0f80fec3fb3fe
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 4591784817
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03ec0c8c3233c803d33f40c100c3c30c307cfd
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0ccc0fcff8ffe03fb0fe0ffbffe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 6191784817
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f33f8c3203fbcfe3ff403d0ff7cf000c0cf00307ffd
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 20527784937
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d0cf43cc00c033003300c1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3fe33c8ff203f8c3f
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 20527784957
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80c100c00cc0c0403d
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 20527785137
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04003d03ff03ffc0030430fc00ff00ff0000c003f0003f033fc
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc303f3c0fcf0ff0c3f833fe03ff43032003f83ffe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 24751784817
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c803d00c0330030433d
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0ff83c330fc0ff
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 25391784817
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff83ffe0c0c800fe0c3f8003d00ff400c1000c00ff003f040ffd
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffc30ff3c3fcf03f03fcc303f003fc03ff
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 127784837
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80c100c000c033003d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 127784857
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe0304030033003d
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 127784937
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c33fc8f3233c80fe0cf40c100f40cc00c03300f30c32
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 127784957
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203f80c100c00cc0c0403d
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 447784817
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c333c8ff203f833d30c80c100c033000f4f32
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 767784837
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0fec3fb3f300f40c1c304ccc00c300cf330c32
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 767784857
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0fec3fb3f3c0f70c100f7ccc00c0ccc0304c32
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 767784937
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f33fc8f3233c80fe0cf40c100f4ccc00c030c3f30c32
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 16447784817
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff4c320ff4cfdf3f4ffdf0f403d30f40c100c03f00f040fd
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fffffbcfe3ff80fe30fbc3e33f83f3
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1731144877
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c32030c0c100c000c0c0403d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1667144977
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033cf3230c833233c833d030403d0c300300cc000c0330032
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1731144977
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c32030c0c100c000c0c0403d
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1539145177
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 1667145177
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0ff00c100f433c00c033000f00fc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3f23cc80f233c8ff2
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 2179145177
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0ff33fc03040fc00c003cc0f30fc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cff203c8cf20fc83f3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1667145197
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf43fc030433c00c033000f00fc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033cff230c8f3233c80c3
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1731145197
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc32030c0c100c003c0c0403d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 4236744817
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f3200f433d00c03300304032
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c30f0c0cf0c380ce0fc8ff200383ce
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 4876744817
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc1ccfc000c1c0304c3f0000c003f0c0fc033f0
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff703fd30ff4003d33f043fc1cff0403fd
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033b000e30038303233ff40032c00c8000e
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cc0f30033c00f3cc33833ceccf3b00f3
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 4879944817
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073f03fc0cf000c00f0c3c03f0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403d0f073c13f040fd
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3ce3f380ce30c800e3038cce
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cf0f3003c0cf
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 6150344817
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c3c00c100c303003c30c1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033cc32c0f40fdc3f4c0e
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 6182344817
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf00cc00f30fbcfd30cbc3e03f43c100f40f000c3c300304cfd
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 7683144817
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3233c8ff200f433d00c03300304c32
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 8963144817
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c80cf03040300c0403d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 10307144857
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03320330c003d000c0030c003043032
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 10307144897
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30033c03320000c00c300304003d000c0000c00c303032
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 10307144937
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf430c00c000c0304332
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 10307144957
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c303200cc80cc300c0400c1000c0030c03004003d
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 10307144997
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033cff23cc8cf2000cc3200f433d0c300300cc000c0304332
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 10307145057
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x107b2e8a78a8000382000003c1e480898007c4144f07dc2af513c6f70abd01160000e08089ee0fc3144f00002a740899e0fc310000000c8040000000180001003c26f000441ec9dc0008000163513c00f0abd
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x113c6f7b85744f003ee15d13c1f7b8570011b83d93c002000782f0010783d93d13c00078570000783d00c0899f707e20227bdc1f8a78aef7bdc29e2a03ef70a78a9f7bdc2022603c1f880003d97403
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717237935554) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fbdee07dc00786e0f3c1f07b00038000), (unpackWindows 5 3 5 0x2278022600200020000), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717237935554) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 10307145077
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf433c00c003c0304332
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 10307145097
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032cc304003d300f4c33c00304c03c000c0c03000cf030c1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccfcf30c00cf3033f30c30330f30030cccb33320c30c3cc3
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 10307145157
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf433c00c003c0304332
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 10371144817
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc803d00c00c10cf4f32
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 10438344817
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4c03d003f733c100f0433c1000f430c1333c000c1303c00030300c000f0033c330c1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333c0cc30cc3b330e0033f300ecccc8300e00cc8ccfd0c0cb30320ccc8030e
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 10454344817
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c38ff200380c33cc8c320cc803d00c00c10cf4cf2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 10627144817
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c33d30c80c100c033000f4332
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 10691144817
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200cf40f3d0c0c80cc1000c0030100304003d
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c3ff20c3c83cf20cfc80cc3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 10947144857
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200cc8003d30307c0c1c00f7f30c00307330c000c0330c3cc3300c1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf330ccbc332c33cc3cf3
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 10947144937
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03cc0cf33c83323cc8ff20cf40c100f4c0c00c000c3c30c32
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 11030344817
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c833230f433d00c00c100f4f3d
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc830e33cbcf23fc80f3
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
noncomputable def c978M : Machine 4 := unpackMachine4 11078344817
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd333f4003d0cf0733c1300f400c10c304c0f0000c0c030333c330c1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc00cf3033f300e0cc383332cc0c80332ccccb330e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 11142344817
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f033c0f33fc800e303cf3230c833200f40300cc00c10cf4cf2
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 11158344817
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3c0cf03ccff20038c0f3cc8c320cc803d00c00c10cf4cf2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 11273544817
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee6920000e9b9a488ba00ee8b522e8e9ba2d404580003820000d48c804002000058d0000000060000039a91800000000c80400239a958d
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8ba00f774722e8e9ddd1c0004dcd4830008001dcbc0025dd372f01167bba748045ceee9d2011737368997488007bba5d23774eee80001dcd483
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18687515174) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x74ee03deee9ceee3ddce9b80774dcd3b9ae6a40038000), (unpackWindows 4 3 5 0x22e8022c0020000), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18687515174) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 11276744817
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x249e958d0000f48c804002000058d8e167feefc00459ffbbf066167feefc00000003201245803eefc198580fbbf08e1603eefc22ce00fbbd00000000060000049e9180011603eefc311600fbbf0
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x31161f77c71c47003ed7749161f77c718b3003ed7759889f77c318e227ddf0c491c00fb5ddc471fdde2b62cc7f778ad2471fdde2b711c1f778ad8b307dde2b491c1f778ad0009fdde2b40489f77c31
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569866413) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19889ffb65e8e2203ed9780489ffb65e012203ed9788be00f2a3e5f28001ff2998880fb65e8b3800028799ca0000a1ec2f800028799ca0000382e5280000e097ca0000382000003c9e480459e4fe26
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30be00ffdd38b38001f74c8be00ffdd322f8001f74c002000792f6728001f74f0be0007dd38b38001e9f891600ffe6ec45803ff9b89160007e6e6616001f9ba3858007e6ec458001f9b80001e4f483
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441856661086) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1fe7fec07d80f23c9f27a40038000), (unpackWindows 17 3 5 0x459cc2f845f311c12388b30ce52388b311012388b0916470b6616022c0020000), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569866413) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441856661086) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 11279944817
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff23cc8cf230c80fd0ff433200f40c10f043f000c0cf03fc033d
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc3cf33303ccfce3c38ccec0cf3f3
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 11305544817
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x239a958d22ee03ba2d400000032010000d48c804002000058d9908000080633200002010000000060000039a9180210800008071198000201
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22ee03edd1c0459f6eade0000773520c002000772fae2200026780459dcdba65d70001e3b40458000382000003b9a497788007dba
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599820057657) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80ee3b9ae6a40038000), (unpackWindows 11 3 5 0xbae08bb9175c4675c44045c664990842100020000), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599820057657) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 11308744817
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc83fd0cf40fd0f040300fc00c100f4c32
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33cffe33fbcfe3cf8c3ef0f833efcfbffe
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 11334344817
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd003f4c0fd000f433c1ccf04c03dcc30400c10c304c0f0000c0c030333c003c1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f330e033ccc0cfcc03b33320c03803320c0cb30320ccc8330e
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 11590344817
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c3c00c100c303003c30c1
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3033c0c0cf30c8c0ec0f40fdc3f4303
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 11599944817
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f040c100c00f0c3c30c1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0cf03033f003c3f4c323038303
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 11622344817
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0cf30fbcfd30cbc3e03f43c100f40f000c3c300304cfd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 11631944817
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c3040f000c3030c3c0cc1
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcc0cf03fc0cc3ef00f0fdc0f40fd30c8303
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 11651144817
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c0cf00f40300304c32
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 11734344817
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c323cc803d00c0330030433d
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3ce0fc8ff20338303
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 11907144817
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83030cf4c3200c00c100f4f32
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 11971144817
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c303200c0c00c1000c00c0100c04003d
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 12239944817
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfdc307cf00307c3000c0c3033c003d
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cf3ccc333cccff3330cfccec0cfc0e30c8c0e333bc33
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 12271944817
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd33c00c100c0c30f0c003d
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00f303fc0f00cfc3330fbc3e33f8333
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 12291144817
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3ccc333cccff33c0f7cc100f70c100c00c13304c32
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 12588744817
noncomputable def c998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cf40fd0ff43c100c00f0030403d
noncomputable def c998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf23ccbf3233c8ff2
noncomputable def c998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c998tll c998tlr
noncomputable def c998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccc00f303fffe33fbcfe3ff8033
noncomputable def c998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3c3ff0f033fccf
noncomputable def c998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c998trl c998trr
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998tll_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tll.values = true := by
  decide +kernel
theorem c998tlr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tlr.values = true := by
  decide +kernel
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c998tll c998tlr (by decide +kernel) c998tll_closed c998tlr_closed
theorem c998trl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trl.values = true := by
  decide +kernel
theorem c998trr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998trr.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c998trl c998trr (by decide +kernel) c998trl_closed c998trr_closed
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 12611144817
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83330cf4c3200c00c100f4f32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 14595144897
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cb0030304030303003d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 14102345177
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ffc0304f3c00c033030f0cfc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3ce03fcff230c8f3233c80ce
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 18307144877
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c33f0c0307c0c00c0330303030c
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f233c8f32c0c8c32ccc80f2
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0cfc3ff0ccc33fcbc03fc0fcc3
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 18307144937
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cbc0330fc0c100c000c303003d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 18307144997
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fc03d30c8c0c00c000c0304003
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 18307145197
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c3c0304c32
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 18947144937
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc833d30c80c13f33fcc00f4ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff333fcbc33f3ccf3f
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 18947144957
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f3dfcf4c32030403d00c0cccf33033d
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 18947145197
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cc03d30cbcfc00c0cfc0304c3f
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 20486344977
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ccfc0ff0c0330f000c3030ccc03f0
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f04cc1cf300c1c3043c1
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1009tll c1009tlr
noncomputable def c1009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cff4c323ccb0fd0cf733d03f43fd
noncomputable def c1009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfce3038f0e33380ff
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009trl.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009trr.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 20486345177
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc133040c1c3043c1c3f0ff0c0f03f000c3030cfc33fc
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fccce3f3b0ff3fc8c3233c83fd03f70fdcff4c0e
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 20489544817
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c13fc000100c03f0cfc3001
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0e3338fce0ff73fdc0f40fdc3f4c32
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 20620744817
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83fdcff40fd00f703dc3f73c1c3043c13fc00300fc33f00304fc1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff330c0ff030f3ce3f3b0c333380cec33b00e30c800e30383ce
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 20748744817
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cfc0ff00304cf000c00f0c3c03f0
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40fdcf04fc100f70fd
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338c0e30c800ec0380ce
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fccc33f380c3c30c03f
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 20940744817
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04f0103070c13fc030100c03f0cfc3301
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3f43fdcff733d3f0403d0cf40fd
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec33800e30c8cf23fcb00e
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff0c3cf38fce030ccc3
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 21004744817
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40fdcf04fc100f40c1c3073f000c03f03fc03c1
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2c0c8c320ff73fd00c8332
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383ce3c380cec338c0e0c3800ecfc8ff2c03b30e
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcfc303ff0ff330c3c33f380c3c30f3c3
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 21068744817
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd00f433dcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecfc8ff233c80f2c3c83f2ccc8c320cc80320ff73fdc0c8f32
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303300c303000f3ce3f3b00333380cec33b30e303830e3c383ce
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff3c33f0ccc3030f0c30f0f03f
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 21516744817
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030733f000304c3f0000c003f0c0fc033f0
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff73fc1c3f04cfc10ff04003d
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033b000e3003b0032c3ff4cffd000c83032
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc0f3003fc00f3cc33833ceccf3b00f3
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 21580744817
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x320ff73fd03f4fc100f70fd0f040c1c3073f000c03f03fc33c1
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff33cc0ff03cf3ce3f3b0f333380cec33b00e30c800e30383ce
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 21644744817
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04ff000c03f0cfc00c1
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0c8c320fcb3fd03f70fd0ff4032
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3f3c3cccf30fccff3
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 21708744817
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04ff000c03f0cfc00c1
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b03230cb3fd03f70fd0ff4032
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3ce3f38cce30380cec3383ce
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff333cc3f3cfcc0ff
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 20495944817
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f003fc03fd0c0c830ce003040fc1000c030f000fc0003d
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 20521544977
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000733cc00007000130fc3c3f0000c003f0c0fc033cc
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc1c3f04cfc1f3f0733c10030700c10cf040fc1
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8c3fdf0ff43032303f403fd3ff04003d3c0f703fd
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ffcc3f800ffc03ffcf3e03cfb0f3e33cf830fe
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 20521544997
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x147b4804002000048d55e600008040000003201000077b48048420000201990800008040003e8f6900000000060000000ef690011203be992f320000201
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x877d1e9c89c80077c70112001f2f80449df4cbe0008001de9c04480003824e620000e093950007bbd000803bd2d40023e8f4b5227203bd5472ab800099e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591765964957) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df47d1e03bc0038000), (unpackWindows 10 3 5 0x89ce55755e69ca8044de64990842100020000), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591765964957) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 20521545177
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff7f03d000f4f03d00ff7f3fc0030433fc000c003f03cff00fc1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3fffbfffe003fff0fe03ff830fe0c0cbf0323c3f83ffe
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 20521545197
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804044be6f9d44d56f9be751755be6f9d4011203be75135580ef9d40000000060000000ef6900000f9bda4175580ef9d4
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeaf9bd73489a80ef5cdaaea03bd73489abe6f5cdaaea000227400200ef4b5000137b4804002000048d226a00022740023e6f4b5
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31379969) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d5737ceaf93559df3abe5d5677ceaf8044cdf3abe4d56001eaf97558007abe4d620000e0975880003820112001eaf80449df3abe
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aba80077c7226b37cdebeabacdf37af226a001df1c89a9df37af0008001de9c0021df37a7000937cde9eaba9df37af
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603580934846) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f99df37cde03bc0038000), (unpackWindows 7 3 5 0x155d489aaeab4d5602240020000), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31379969) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603580934846) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 20524744977
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f2d2010008000123400000032014ee795e69b27b9e579a6c000078b48053b980f9a6c9ee603e69b000065796900000000060000000f1690011203e69b0044e579a6c
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x373de5799ae0112001f71b73d80f99ae0008bcd1e9889d80f99ae227795e66b889d800099edcf600026793b98000382000995e52d404480003829ee60000e080021f347a6
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537859253) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x449f2bde64ee67caf7993b98007de64eef95e574a7bbe5795d29ee6001f7993bb80f95d29eee03e574b73daf34bcedcf67cd2f3889daf34bce011e03e5748047e5795d2
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2276bcaf37f73daf2bcdfdcf6001f33c89d9f2bcdfdcf67caf37c0021f2bcbf0008bcaf2fe7b9af2bde60112bcaf7993b9af2bde60008001e29c89d8007ccf
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729887055334) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592067120078) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e407c80f15e567cac0038000), (unpackWindows 7 3 5 0x1b9ec89dcf734ee602240020000), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537859253) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729887055334) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592067120078) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 20524745177
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0f83032000f403fdfc0cbf3fc0030433fc000c003f03cff00fc1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3fffbfffe003fff3fe03ff833fe3c3fbf0fe3cff83ffe
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 20524745197
noncomputable def c1028tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804044d6759dc4dd759d6771775d6759dc011203d677137580f59dc0000000060000000ef690000159bda4177580f59dc
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112001eef97788000382226e000227aebb800089e000959bd2d40448000382000137b4804002000048d000803bd2d53788000382
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31379969) c1028tll c1028tlr
noncomputable def c1028trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dd73acef597758007bd64dd67acef597759eb3bd6226f59d573aebbd6755ce01133aceef889b80f55cebaee03d57393758007bd6
noncomputable def c1028trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ebb8007ac7226f3aceabeebbceb3aaf226e001eb1c89b9eb3aaf0008001de9c0021eb37a700093acde9eebb9eb3aaf
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612171656150) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18420022206) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacea03d67599eb3acde03bc0038000), (unpackWindows 7 3 5 0x175dc89baeeb4dd602240020000), c1028t⟩
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  decide +kernel
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31379969) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612171656150) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18420022206) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 20527944837
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0700c1cc33000c130304c3f03003003f0000c30030c0fc030cc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03ff30fe0c0c830fe3c0fc03fdc0ff4003d0ff073fc1c00f4c3fd
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 20527944897
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f003fc30fe00ff43032300fc00c103f0403f0000c030f00c330003d
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 20527944937
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f400c103f04003d00c3030cc000c00c3000fc03ccc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcfc3f3ccfc00ff0c3f83cfe0c0c83c320ccc8f03f
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 20527944957
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd03ff4033d03f04003d03cf433cc0ff300ff0000c003f00c33000c1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffc03ff003fcf0ff3cffc33fe0fff83ff20c3c833f20c3f8f03f
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 20527945097
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f003fc03fd0c0c830fe003040fc1000c003f00c3f0003d
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 20527945137
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1000f40ffc0fff000c10c3f003fc000c003f003fc033fc
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc00ff3c3fcf3ff0cff83ffe03ff430320c3f8f03f
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 20527945157
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f003fc03fd0c0c830fe003040fc1000c003f00c3f0003d
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 20527945197
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff400c103f04003d0c3f033fc000c003f003fc03ffc
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff3c0fc00ff0c3f833fe0fff8f0ff
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 21308744817
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd0f0403d00c03f003040fd
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffefff83f333fbcfe30fbc3e03f83fe
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 21766344817
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0e03ff0fdc0f40fd30c8fc10f073c1c304030c0c00c1330403d
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 21839944817
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff303b0fd30cb00300f73c13f070c100c00c10f040fd
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 22479944817
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff30c80fdc3f4c0e3f043c1cf040c100c0c30c30403d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 21798344817
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fff3f4c3230f803d03f40c100c3c300f04cfd
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
