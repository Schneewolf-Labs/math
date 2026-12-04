import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2905M : Machine 4 := unpackMachine4 21923333397
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccfe3ff83033ff4c3e0fc40fd33f4f3e
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 24483333397
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc43ccfc33cccff303f0ffc3f3000c3c30f3c3c0c
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0c0c3c330fcf3e33f8ffd33f43fd30f8ffe
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 227493397
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0c3c200080c230f83cc03c400c00c3c300330cfd
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 228293397
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3e0308cfd3ff43c20f33cf0ffc033000c3c30fcc00f1
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 228613397
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf80c200083020f08cfd0f300f1f3c0030f0c3f30ffc0ffd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 228773397
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303083c230f80f100c3c300f30cfd
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 229253397
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f83033ff40f20fc80f130f40cc00c3c300f30cfd
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 230213397
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c83f230f80f100c3c300f30cfd
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 16931333397
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f80f0300f0c00f1000c0f03000f3030fd
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 419333397
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf830333f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 484293397
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc400c0f33cf000c3c30fcc3ff0
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf0233f4ffd3008c3e
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 485093397
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3e30c8cfd3ff4f3200c7ff00f33f3000c3c30f3c00f1
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 485573397
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43cc00c40f1f3c3ff000c3c30fcc00cc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c303fc0fcc330f8f3e3ff4c323ccbc03
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 485893397
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf8c3233f4ffd3cc803103303ccf3c0030f0c3f30ffc00f1
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 547493397
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83030008cfd3ff4c3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 547973397
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8ffd0008f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 548293397
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0c00233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 548613397
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0c00233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 548773397
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8ffd0008f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 550053397
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0c03233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 550213397
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f8f3e03c8ffd00c83f203c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 550373397
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cf83030cc8ffd00c8c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 611333397
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc3e33f4ffd3cfbff00f33f3000c3c30f3c00f1
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 3299333397
noncomputable def c2928tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a0073734000001cdc500004d77714000175ddc500004d77180000000006000548000180a35200006000005d77180
noncomputable def c2928tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf35dd6e005c80735b8a37201cd6e28da5d77734016935ddcd28da4d77734016975ddcd000380735b8
noncomputable def c2928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807298471732) c2928tlll c2928tllr
noncomputable def c2928tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x152bbae1700548e6b85ca35239ae1728dcdd775b8a37335dd6e0003dd775b8017375dd6e28d4800384c
noncomputable def c2928tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa368000db04b4680039a56d1a000e6940002eebb9d0000000ca040002ee3281000039aee7400280039a5
noncomputable def c2928tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2805870803036) c2928tlrl c2928tlrr
noncomputable def c2928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24911508920) c2928tll c2928tlr
noncomputable def c2928trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1abbaef95b468e6bbe5000abbaef940028e6bbe5a36839adb0405a2eeb6c1a368bbadb04b468e6bbe5
noncomputable def c2928trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d1b35dd2b9b4680734ae2d1b35dd2b8002dd7748e000a0001239b46800048e000b35dd238b4680734ae
noncomputable def c2928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874399771621) c2928trll c2928trlr
noncomputable def c2928trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d1b35c289c002cd70a272d1b35c289cb468070a276d1b75dd2b80000e6e3830000bbb8e0db468070a27
noncomputable def c2928trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d1abbbb34c002aeeecd32d1abbbb34cb468e6ecd32d1b75c289db46dd70a27000a39bb34db468e6ecd3
noncomputable def c2928trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769067559) c2928trrl c2928trrr
noncomputable def c2928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774936949934) c2928trl c2928trr
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24174311105) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175de6bb80735dd639ac0018000), (unpackWindows 6 3 5 0x28da00b46d1a5a340028000), c2928t⟩
theorem c2928tlll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlll.values = true := by
  decide +kernel
theorem c2928tllr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tllr.values = true := by
  decide +kernel
theorem c2928tll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807298471732) c2928tlll c2928tllr (by decide +kernel) c2928tlll_closed c2928tllr_closed
theorem c2928tlrl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlrl.values = true := by
  decide +kernel
theorem c2928tlrr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlrr.values = true := by
  decide +kernel
theorem c2928tlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2805870803036) c2928tlrl c2928tlrr (by decide +kernel) c2928tlrl_closed c2928tlrr_closed
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24911508920) c2928tll c2928tlr (by decide +kernel) c2928tll_closed c2928tlr_closed
theorem c2928trll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trll.values = true := by
  decide +kernel
theorem c2928trlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trlr.values = true := by
  decide +kernel
theorem c2928trl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874399771621) c2928trll c2928trlr (by decide +kernel) c2928trll_closed c2928trlr_closed
theorem c2928trrl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trrl.values = true := by
  decide +kernel
theorem c2928trrr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trrr.values = true := by
  decide +kernel
theorem c2928trr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769067559) c2928trrl c2928trrr (by decide +kernel) c2928trrl_closed c2928trrr_closed
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774936949934) c2928trl c2928trr (by decide +kernel) c2928trl_closed c2928trr_closed
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24174311105) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 9699333397
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f33c0c3fc3ff0fc30cf0f3c3f3000c3c3003c03f0
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cffe3cf8cfe0ccc3fd3ff403d03c43f133f4c3e
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 10979333397
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303ccf030ff0ffc3f0cf3c3f3033c3c3000c0c303cc03f0
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3ff8f3e33f833300f83fd3ff40fd03c43f133f4c3e
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 2083333397
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7fcc0f30fcc03c7c0c0fc33f003c0030c0c3c30c3c3ccc
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303fffe0ccfc0ff3fbc3e33fbcfdffc4cfd30f8ffe
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 8483333397
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03cf0fe0c3f4303e03ccc03cc003c4300c000c0f030fc03033f1
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 11043333397
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333c03c30fd0c0f8f0fe00f3000f1000c0f030fc03033f1
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 2) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 14883333397
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc4cf10fc7fcc0f30fcc03c7c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff8333f0ffcfef0f8cfefff7cfd0ff4ffd30f8ffe
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 21283333397
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc7fccf3303cc3f300f1
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3f4ffdfff7c3e
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0ccfc3f
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 22563333397
noncomputable def c2936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33ff0f033cf000c3c30fcc03f0
noncomputable def c2936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f13fc40f10f30fccff30cf1
noncomputable def c2936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2936tll c2936tlr
noncomputable def c2936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3f4ffdfff7c3e
noncomputable def c2936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0ccfc3f
noncomputable def c2936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2936trl c2936trr
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tll_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tll.values = true := by
  decide +kernel
theorem c2936tlr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tlr.values = true := by
  decide +kernel
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2936tll c2936tlr (by decide +kernel) c2936tll_closed c2936tlr_closed
theorem c2936trl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936trl.values = true := by
  decide +kernel
theorem c2936trr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936trr.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2936trl c2936trr (by decide +kernel) c2936trl_closed c2936trr_closed
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 25123333397
noncomputable def c2937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c2937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cf4cfdf3f4ff1ff300f133c4c3d
noncomputable def c2937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2937tll c2937tlr
noncomputable def c2937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33303cc3f3fcfbcfe30fbc3e3cfbffe
noncomputable def c2937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c2937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2937trl c2937trr
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tll_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tll.values = true := by
  decide +kernel
theorem c2937tlr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tlr.values = true := by
  decide +kernel
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2937tll c2937tlr (by decide +kernel) c2937tll_closed c2937tlr_closed
theorem c2937trl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trl.values = true := by
  decide +kernel
theorem c2937trr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937trr.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2937trl c2937trr (by decide +kernel) c2937trl_closed c2937trr_closed
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 868293397
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1003030c0f33cf000c3c30fcc3ff0
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f8f3e00cccc23ff4c023c08fc2
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 869893397
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333c8ff230f80f100c3c300f30cfd
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 3491333397
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd0c3f40fcc003c7c03d3cfc0fff0000c0f0303c3c003cc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf0c0f80f330cff7cffd0fff433f3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 9891333397
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf43cc03c4c3df3c3ff000c3c30fcc00cc
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf33ff4c3e3cf8ff3
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 11171333397
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccf33cf83333fccffd03c4cfdffc0030f0c3cf00f30c3e
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 10019333397
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccfe3ff83333ff4c3e0fc403d33f4f3e
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 11299333397
noncomputable def c2944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f33c0c0fc3ff0fc33f3003c3c3000c0c303cc3cf0
noncomputable def c2944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cffe3cf8cfe0cccffd00f80fd03c43f133f4c3e
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  decide +kernel
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 1123333397
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf833333f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 1187493397
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf3e00cc0c233f4ffd30f83cc003030cf3c0030f0c3f30ffc00f1
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 1188293397
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83330308cfd3ff4c3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 1188613397
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33330f8f3e0c08ffd00080c203c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 1188773397
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccc0c233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 1189253397
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8ffd3cf4cfd03c80f103303ccf3c0030f0c3f30ffc0c3d
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 1189413397
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccc0f233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 1190213397
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83330fc8ffd03c8c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 1190373397
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf83330fc8ffd03c8c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 1251333397
noncomputable def c2954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cf8ffd30f833303c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2954t⟩
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  decide +kernel
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 35333457
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f4c3e0ff0030f0c00f1
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 99973477
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3fbc0233f7cfd30f80f13ff3ffc0ff0030f0c3c3ccff30f1
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 163973477
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc00c43fc00c3c30f0f33fc
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbc0233f7cfd3008c3e
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 227973477
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c30f0f33fc
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcfe000cc3ef3f4002f008cfe
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 291973477
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff03fc00c3c30f0f33fc
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcfe000cc3e33f7cfdf008cfe
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 419973477
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffc0fc3c3c00c0c30f0c3cfc
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcfe3ffbffe30fbc3e33f7cfdf008cfe
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 483973477
noncomputable def c2961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3fbc0233f7cfd30fbc31fff0c310ff0030f0c3c3c3ff00f1
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2961t⟩
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  decide +kernel
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 547973477
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfef00bcfd3008c3e03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 739973477
noncomputable def c2963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc03f000c0c30f0c33f0
noncomputable def c2963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c2963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2963tll c2963tlr
noncomputable def c2963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdffc40fdc3f7cfd
noncomputable def c2963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c2963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2963trl c2963trr
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2963t⟩
theorem c2963tll_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tll.values = true := by
  decide +kernel
theorem c2963tlr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tlr.values = true := by
  decide +kernel
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2963tll c2963tlr (by decide +kernel) c2963tll_closed c2963tlr_closed
theorem c2963trl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963trl.values = true := by
  decide +kernel
theorem c2963trr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963trr.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2963trl c2963trr (by decide +kernel) c2963trl_closed c2963trr_closed
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 803973477
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4ffcfff03fc00c3c30f0f33fc
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc02c3c4cfdf3f4c3e
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 867973477
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff03fc00c3c30f0f33fc
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc0233f7cfd3008c3e
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 931973477
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c30f0f33fc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfef3f7c0230fbcfe
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 1059973477
noncomputable def c2967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff03f0f0f0cf000c3c30f3c3cfc
noncomputable def c2967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03333fbcfe3ffbc0230f8ffdf3f43fdfff7c3e
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2967t⟩
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tl.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tr.values = true := by
  decide +kernel
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 1123973477
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c43fc00c3c30f0f0ffc
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c3e33f7cfdf00bc3e
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 10276773477
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc03c7c3cf3f3c3000c0c300fc03fc
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcfe3ffbffe30fbc3ef3f7c0200f8cfe
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 23076773477
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3c3c00c3c3030f03fc
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef3f7c0230f8cfe
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 101573477
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13ff3ffc03c7c3c00c3030f0c03fc
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 165573477
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcc0c43fc00c3c30f0f33fc
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3233f7cfd30c8c3e
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 229573477
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c30f0f33fc
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcfe300cc3ef3f7032f0c8cfe
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 293573477
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c30f0f33fc
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfef3f7c3230fbcfe
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 421573477
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfef0c8cfdf3f4c3efff03fc3ff0c3c00c3c30f0f00f1
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 485573477
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f8cfef3fbc32f0f4cfdf3f4c3e
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 549573477
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfe30fbcfdf0cbc3e03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 741573477
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbcfdf0c8cfe03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 805573477
noncomputable def c2979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0c8cfdf3f4c3ef0c4ffcfff3c3c00c3c300ff00f1
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2979t⟩
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  decide +kernel
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 869573477
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbcfdf0c8cfe03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 933573477
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbcfdf0c8cfe03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 1061573477
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 1125573477
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbcfdf0c8cfe03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 1189573477
noncomputable def c2984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbcfdf0c8cfe03c4ffcfff3c3c00c3c300ff0cfd
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2984t⟩
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  decide +kernel
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 10278373477
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c43f13ff3cfc0ff3ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccff3fbf3e33f8ffe0cf8c3ef0fbffd0ff4ffdf0c8f3e
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 23078373477
noncomputable def c2986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c2986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef0c8c3ef0f83fe
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2986t⟩
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  decide +kernel
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 2595333497
noncomputable def c2987tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa989cf3da8000b3db6e90a988013da82a6203cf6a00001f6d79400000000600054800018000007db46000000079794
noncomputable def c2987tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79ce7dd0015333ee2d00078007dd0001e039f74005480fb8b42a6209cf6a0a989e73da82a6339cf6a00549cfb8b4
noncomputable def c2987tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728211865000) c2987tlll c2987tllr
noncomputable def c2987tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131500e799d03e80000e35315000099d4c54001e6740000003281016e099f74005b9e67dd0016f399f7400006da3281
noncomputable def c2987tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1315027399d4c5403ce6753151cf399d4c5533ce6753154e6799d4c55339e675315026799d4c54799e675315001399d
noncomputable def c2987tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311337511325) c2987tlrl c2987tlrr
noncomputable def c2987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2093907408) c2987tll c2987tlr
noncomputable def c2987trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfa00073ed015279edb14054ce7b6c5000b33edb740001cfb6bd4c5539ce6740028003ca5000003edaf4054827b6c5
noncomputable def c2987trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7a4cf33ed2de8004cfb4b7a00f33ed2de873ccfb40fa1e673ed03e8739cfb40fa4ce73ed03e8099cfb40fa4e673ed
noncomputable def c2987trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67109811181) c2987trll c2987trlr
noncomputable def c2987trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b9e7ba37001e73ee8dc007ccfba37016e09ee8dc0029f6d48e2de879ccfb4b7a4e733ed000a000123800780fba37
noncomputable def c2987trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a63399d5bca98826756f2a62799d5bca989ce756f001e000e99ca98800756f2a62039d5bca98cce756f
noncomputable def c2987trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24644139575) c2987trrl c2987trrr
noncomputable def c2987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788665938925) c2987trl c2987trr
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311339133341) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x139ecf3d827b99f673ec07dce733ce609ce6799cf301e6004cfb6ce673cce099e6739ce701ce001c0018000), (unpackWindows 6 3 5 0x5b9531001e02a40028000), c2987t⟩
theorem c2987tlll_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tlll.values = true := by
  decide +kernel
theorem c2987tllr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tllr.values = true := by
  decide +kernel
theorem c2987tll_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728211865000) c2987tlll c2987tllr (by decide +kernel) c2987tlll_closed c2987tllr_closed
theorem c2987tlrl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tlrl.values = true := by
  decide +kernel
theorem c2987tlrr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tlrr.values = true := by
  decide +kernel
theorem c2987tlr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311337511325) c2987tlrl c2987tlrr (by decide +kernel) c2987tlrl_closed c2987tlrr_closed
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2093907408) c2987tll c2987tlr (by decide +kernel) c2987tll_closed c2987tlr_closed
theorem c2987trll_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trll.values = true := by
  decide +kernel
theorem c2987trlr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trlr.values = true := by
  decide +kernel
theorem c2987trl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67109811181) c2987trll c2987trlr (by decide +kernel) c2987trll_closed c2987trlr_closed
theorem c2987trrl_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trrl.values = true := by
  decide +kernel
theorem c2987trrr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trrr.values = true := by
  decide +kernel
theorem c2987trr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24644139575) c2987trrl c2987trrr (by decide +kernel) c2987trrl_closed c2987trrr_closed
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788665938925) c2987trl c2987trr (by decide +kernel) c2987trl_closed c2987trr_closed
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311339133341) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 4131333497
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6de3281000a000f2b40558f3b9bc002201e7760000000328100019dbc6026ca800048c0000000060005580001808d9600006000000079894
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x88003b672ae601e59bd2630000303aa4c0000c0d9548000303000b9dbd6397360003ae600003cedf14002800058e046c0001638c630000303
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75967249581) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf3b00f39dbc0018000), (unpackWindows 12 3 5 0x46d3654ab980115cd802ad954d526498c63180028000), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75967249581) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 4259333497
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040007e23281ab2e0071ef00558f7fac4002601eff82acb800048c000001ee65278580001800000000060005580001800001bfc4602acb80067a4
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19778000e732aea01ed9fd974800030365de000386c0098003c6f04f00001638002eff158e04f0000f6b40000f7f8cd000a00016397560003bee
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104429) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7f00f7bfc40018000), (unpackWindows 8 3 5 0x4f1565caba80135d5802ac0028000), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104429) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 4387333497
noncomputable def c2990tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x6d86d884f84f6cb0014b5437613e13054c5d10000007c6000001613e13db2c0056d884f84f6cb000000037613c3002d5317000000243004d82c0000003000000000000000c0000052c00000030031b60b0000000c00000000000375314
noncomputable def c2990tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1400000dd2d0004d800000374b4b54c6c0003761600000000000031404000001d84f0c50114b54c0007dd6d7182d530001f75b5c00014b00376154f056d82c00dd8553c61b60b00376154f000004c000376160
noncomputable def c2990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1972775938136727856) c2990tll c2990tlr
noncomputable def c2990trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x2d5317000006449852d53000000d7760000050000002c38001360000000b0e0000050dd84f2c3986d82dd84f84f5514b54c0037613db400052dd84f84f552d531700001f751400000000dd84f4d15b60b7613e13d5582d53000dd84f6d
noncomputable def c2990trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x14b54000374c876d82d50000dd321d86d86dd84f8583f00001300000361dcb54c6c00007d87754c5c9000000180c00056dd84f8583f54c6d80000002df8015b6037613cb866d86d80dd84f2e1856d86dd84f8583f
noncomputable def c2990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1742139890327410550) c2990trl c2990trr
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1527201859771620653) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0x37617613e100001f0000dd0dd84f000003000000), (unpackWindows 19 4 6 0x61b61b15b61b2d531b00015b6d86d854c6d80056d80004d82d53176d82d50052d500001360b54c14b54c61b60b15b60b00014b000005000000), c2990t⟩
theorem c2990tll_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990tll.values = true := by
  decide +kernel
theorem c2990tlr_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990tlr.values = true := by
  decide +kernel
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1972775938136727856) c2990tll c2990tlr (by decide +kernel) c2990tll_closed c2990tlr_closed
theorem c2990trl_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990trl.values = true := by
  decide +kernel
theorem c2990trr_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990trr.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1742139890327410550) c2990trl c2990trr (by decide +kernel) c2990trl_closed c2990trr_closed
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 3) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1527201859771620653) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 4771333497
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6de3281000a000f2b40558f3b9bc002201e7760000000328100019dbc6026ca800048c0000000060005580001808d9600006000000079894
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x88003b672ae601e59bd2738000383aa4e0000e0d9548000383000b9dbd6397360003ae600003cedf14002800058e046c0001638e738000383
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75967249581) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf3b00f39dbc0018000), (unpackWindows 12 3 5 0x46d3654ab980115cd802ad954d52749ce739c0028000), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75967249581) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 4963333497
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcdb36fbfefcac015731efeffb0000000007b89400005fbfefcac01736fbfefcac666dd00000180000001efef1800000000000180000ab00000180046cb000001805cd950000048c
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x5cd95000077a50000500003dad5cd990007bfd8000000000328100000dfde32812ae6c000efcd4b2e6c000efcd4000ab00f7f9bc2e6cb00f7f9bcb66cb00f7f9bc000110007bfd8
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3616788185022384) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x51efef58e9b33600000e9e9b33600003df5000050000058e002360000058eb66cbdfdff7cd2ae6c00f7f7e50000000f7f7c5000abdfdff7cd2e6cbdfdff7cdb2e6c00f7f7e5
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x15730007b67fcd9730007b67f2e6d9dfdffb3fb66d9dfdffb3f0001100003b6f9b2a9000003835cd9900007b3fb2e6c00003aee017361efef5fecdb361efef5fe000b9dfdffb3f
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 754728833137390) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2430951505325) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xf7fdfdff0007b1efef000070000300000), (unpackWindows 19 4 5 0xb66d92e6d95cd99000b9cdb369b33601736002365cd95cd9730157300011b2e6c2ae6cb66cb2e6cb000ab0000500000), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3616788185022384) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 754728833137390) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 3) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2430951505325) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 5027333497
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f78ca040028003dad002601eff819788000e9c01563dfeaf000000032818c620003a72acb800048c000001ee65278580001800000000060005580001800001bfbc602f188000e9c
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26000f1bcaba807b67f8c7a0000e0d97880078f665d20000e0ef1e80003838c62001e3daacb80078a65d58000efb813c000058e00003dfdf34002800058e000bbfbd63af1880078f6
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84825619885) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7f00f7bfbc0018000), (unpackWindows 11 3 5 0x9e2acb95750026cbc6f18c6315d5802ac0028000), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84825619885) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 5091333497
noncomputable def c2994tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1b61b6217613db2c0052d50dd85d84c000000000037531400000585d84f6cb0015b6217613db2c31741f0000000c0000000037613c3000000000000000c0000052c00000030001360b0000000c00b54c5c00000090c
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x37613d34000001d84f0c50100000500000374b400136000000dd2d15b60b00376155d186d82c00dd8557400014b00376154f0b54c5c0003761400000130000dd858000000000000c501
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1972775938136957232) c2994tll c2994tlr
noncomputable def c2994trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x14b54c0000035dd8001360000000b0e0000050dd84f2c39531740000001f1e60b54c003761757553174000000dd7d15b60b7617613d5586d82dd85d84f5514b54c0037617574000014000000b0e
noncomputable def c2994trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x6d82d50000dd321d86d86dd85d8583f00001300000361dc014b54000374c872d5317000007409c00056dd85d8583f0056d80dd85d2e19b61b60376174b8654c5c90000001c0c56d86dd85d8583f
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1742139890327410550) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91111386795861) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0x7617610037610dd85d0000dd0dd84f000003000000), (unpackWindows 18 4 6 0x61b61b15b61b00015b6d86d80056d80004d82d53176d82d50052d500001354c5d060b54c14b54c61b60b15b60b00014b000005000000), c2994t⟩
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994tll.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994tlr.values = true := by
  decide +kernel
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1972775938136957232) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994trl.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994trr.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1742139890327410550) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 3) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91111386795861) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
