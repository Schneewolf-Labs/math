import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3298M : Machine 4 := unpackMachine4 15426596477
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300303fc3cdcf3703203c70f100c0cf03030c0d
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 15490596477
noncomputable def c3299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034c3103c70f133c0c0c00c0c30f0c0031
noncomputable def c3299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00c03fc0ff3cdc334ccd0f37032
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3299t⟩
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299tl.values = true := by
  decide +kernel
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299tr.values = true := by
  decide +kernel
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 15618596477
noncomputable def c3300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ffcf37032000f0f13034c0c00c0cf003c43cd
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3300t⟩
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  decide +kernel
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 15746596477
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c4cf000c0c30f0c0c0c
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00c03fc0ff3cdc334ccd0f37032
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 15810596477
noncomputable def c3302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc00f03fcf34ccd0f37032c3c4c3103c4cf000c3c303030c0d
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3302t⟩
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  decide +kernel
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 15938596477
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c0c00c3c3033c0c31
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0ff0030f373cdc0c8c03
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 16066596477
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c4cf000c0c30f0c0c0c
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0cc03fc0ff3cdc334ccd0f37032
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 16130596477
noncomputable def c3305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0cf03fcf34ccd0f37032c3c4c3103c4cf000c3c303030c0d
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3305t⟩
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  decide +kernel
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 16258596477
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f13034c0c00c0cf0f3c00f1
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff0333f37fcdc0c8c33
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 16386596477
noncomputable def c3307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f37032c0cc0f100c0cf03030c0d
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  decide +kernel
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 16450596477
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4c0c00c0cf0f3c3c0c
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fffcd0f373cd3f37032
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 16578596477
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f13034c0c00c3c3033c0c31
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc0ff0ffccf3cf37032c0cf03f
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 16648996477
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f130300cc00c0c3033c30cc
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0038c0e00ff032c3343cdcf34c32
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 16680996477
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4ccd30c7c3103c4c0c0330cf000c3c30f3c30cc
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03e30fb03fff370320f373cd3f34c32
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 16703396477
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03230f80f100c0cf030303cd
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 17986596477
noncomputable def c3313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0300f1c3c7cf000c303033c0c0c
noncomputable def c3313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffcd0f373cd3f37032
noncomputable def c3313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3313tl c3313tr
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3313t⟩
theorem c3313tl_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tl.values = true := by
  decide +kernel
theorem c3313tr_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tr.values = true := by
  decide +kernel
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3313tl c3313tr (by decide +kernel) c3313tl_closed c3313tr_closed
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 18050596477
noncomputable def c3314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf3c0c0c00c0c3033c3031
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffc0c8c03cf34fcdff37c03
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3314t⟩
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tl.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 18114596477
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc0c8fcdff37c030f340f1c3c7cf000c0cf030333cd
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 18178596477
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370f10f34c0c00c0cf0f3c00f1
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff003ff37032000fc03
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 18306596477
noncomputable def c3317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0cbc0330fc0f100c0cf030303cd
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3317t⟩
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  decide +kernel
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 18370596477
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d30370f130c40f10034c0c00c7c3000c0c3033c3031
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc03f300fc03c0ff032000c3cdc334ccdcf37003
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 18498596477
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0cbc0330fc0f100c0cf030303cd
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 18626596477
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370f13337ccdf3c0c0c00c3c3033c00f1
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc333f37fcdc0cbc33
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 18690596477
noncomputable def c3321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf3c0c0c00c3c3033c3c31
noncomputable def c3321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffc0c8c33cf34fcdff37c33
noncomputable def c3321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3321tl c3321tr
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3321t⟩
theorem c3321tl_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tl.values = true := by
  decide +kernel
theorem c3321tr_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tr.values = true := by
  decide +kernel
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3321tl c3321tr (by decide +kernel) c3321tl_closed c3321tr_closed
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 18818596477
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc0c8fcdff37c330f340f1c3c7cf000c0cf030333cd
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 19010596477
noncomputable def c3323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f100c0cf030330f1
noncomputable def c3323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30ffc33cf3703230cc03f
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3323t⟩
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  decide +kernel
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 19138596477
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3c43cdcf34c0c00c0cf0f3c00f1
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3fc0cbc3330fc0ff
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 21768996477
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4c0c00c0c3033c0ccc
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff00e00ff3cd03370cd0f37032
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 21800996477
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1c3c4c3103c4cf13330c0cf030cf000c3c30f3c3ccc
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03eff37032c0fc3cdcf34ccd3fc7ff1f334fcd
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 23055396477
noncomputable def c3327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8c0f200f3400f103fc40fcd0cf303ff00c03033f0000c030f003fc03fcc
noncomputable def c3327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ff003ff00ffc0ffcc3ce33f38cff230fc80ff23033b003f
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3327t⟩
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tl.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327tr.values = true := by
  decide +kernel
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 2) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 23087396477
noncomputable def c3328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0ff3000f103fc4300c000c030f003fc033cc
noncomputable def c3328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff003ff30ffccffccffe00fc8c0fe30ffb303f
noncomputable def c3328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3328tl c3328tr
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3328t⟩
theorem c3328tl_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328tl.values = true := by
  decide +kernel
theorem c3328tr_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328tr.values = true := by
  decide +kernel
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 2) c3328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3328tl c3328tr (by decide +kernel) c3328tl_closed c3328tr_closed
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 24450596477
noncomputable def c3329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f000c3cdc0c80c3003403103c4cf000c0c3030300cd
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3329t⟩
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  decide +kernel
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 24578596477
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0320f0c0f100c0cf030303cd
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 24706596477
noncomputable def c3331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ffc3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3331t⟩
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  decide +kernel
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 24770596477
noncomputable def c3332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cdc0c83c3303033100c0cf03fc00f1
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3332t⟩
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  decide +kernel
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 24898596477
noncomputable def c3333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc003c3cb3f20c0f03203c43cd303003033c0ff03c33332
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3333t⟩
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  decide +kernel
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 25090596477
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ccdc3c7c0df334c0c30c4cf000c3c30f3c00f1
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3fcfff3c0ffcf30fcf033ff3703233cf3f3
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 25218596477
noncomputable def c3335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff03c43cd00c0cf03033032
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3335t⟩
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  decide +kernel
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 25538596477
noncomputable def c3336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0c83f303fc0f100c0cf030303cd
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3336t⟩
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  decide +kernel
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 2612477
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f20f37032ccc8c0c3c30cf000c03303fc00f1
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 2620477
noncomputable def c3338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10f34c0c00c0cf03fc0331
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3338t⟩
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  decide +kernel
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 79428477
noncomputable def c3339tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0ccf0f33c00cf0000c030f0cc3c30cf0
noncomputable def c3339tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33030cccc33000cc3f3c3fcf00c03300cc
noncomputable def c3339tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c3339tlll c3339tllr
noncomputable def c3339tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3333ccc3f333cccc033330ccc333303ccc
noncomputable def c3339tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc433f1ccfc4c3f1c03c403f1c0fc7c3f1
noncomputable def c3339tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3339tlrl c3339tlrr
noncomputable def c3339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3339tll c3339tlr
noncomputable def c3339trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf37c3cd00f3703cd30f3433cd
noncomputable def c3339trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccb3f323fccbcf3203ccb0f3233cc83f32
noncomputable def c3339trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3339trll c3339trlr
noncomputable def c3339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f0f03c330f0f0003ffc38000300f0f3f0ef3c383f0ec3c38c00ef00380f0e33c38ff0e
noncomputable def c3339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3339trl c3339trr
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3339t⟩
theorem c3339tlll_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tlll.values = true := by
  decide +kernel
theorem c3339tllr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tllr.values = true := by
  decide +kernel
theorem c3339tll_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c3339tlll c3339tllr (by decide +kernel) c3339tlll_closed c3339tllr_closed
theorem c3339tlrl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tlrl.values = true := by
  decide +kernel
theorem c3339tlrr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tlrr.values = true := by
  decide +kernel
theorem c3339tlr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3339tlrl c3339tlrr (by decide +kernel) c3339tlrl_closed c3339tlrr_closed
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3339tll c3339tlr (by decide +kernel) c3339tll_closed c3339tlr_closed
theorem c3339trll_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trll.values = true := by
  decide +kernel
theorem c3339trlr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trlr.values = true := by
  decide +kernel
theorem c3339trl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3339trll c3339trlr (by decide +kernel) c3339trll_closed c3339trlr_closed
theorem c3339trr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339trr.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3339trl c3339trr (by decide +kernel) c3339trl_closed c3339trr_closed
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 143428477
noncomputable def c3340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef4015bcd8000a001da80054015bcd82bd0056f360002800040c00000000602d2280001800000d81c600002b60740c
noncomputable def c3340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bd00a6f360054029bcd82bd00a6f360af40e1bcd82bd0756f361ef41d5bcd80150386f361ef40e1bcd8
noncomputable def c3340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22579363032) c3340tlll c3340tllr
noncomputable def c3340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57829b464015e386d190af78e1b4647bde386d190af79d5b4642bde056d191ef7815b464015e756d191ef79d5b464
noncomputable def c3340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45a400028751690003815000003b605400040e32817bde0a6d19116900002810000000ca05169000050d
noncomputable def c3340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753635275876) c3340tlrl c3340tlrr
noncomputable def c3340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489524836) c3340tll c3340tlr
noncomputable def c3340trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57d3797a12bdf0de5e85ef7c3797a1000b4de5e84002c3797a1015eade5e84af7ab797a17bdeade5e84057c3797a1
noncomputable def c3340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2c03ab728a8b000adca7a2c002b7280001db03827bdf4de5e85169000753501500000e080541db0b1e
noncomputable def c3340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753720072097) c3340trll c3340trlr
noncomputable def c3340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bd003aadb9ef4000ab6e2bd003aadb9e8b0014dca2a2c01c3729e8b0070dca2a2c0053728af4000ab6e
noncomputable def c3340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a2c000254de8b00039432a2c03b650de8b000092b7bd001c2db8af40014b6e7bd00052db9e8b000792b
noncomputable def c3340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752693480302) c3340trrl c3340trrr
noncomputable def c3340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2098897792458) c3340trl c3340trr
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716674977) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x14d8e1b3ab6056c00a1db000e003b4075000a6c0e001c0018000), (unpackWindows 11 3 5 0xf458a8b22d27bde57bc057bde82bd002a00028000), c3340t⟩
theorem c3340tlll_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tlll.values = true := by
  decide +kernel
theorem c3340tllr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tllr.values = true := by
  decide +kernel
theorem c3340tll_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22579363032) c3340tlll c3340tllr (by decide +kernel) c3340tlll_closed c3340tllr_closed
theorem c3340tlrl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tlrl.values = true := by
  decide +kernel
theorem c3340tlrr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tlrr.values = true := by
  decide +kernel
theorem c3340tlr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753635275876) c3340tlrl c3340tlrr (by decide +kernel) c3340tlrl_closed c3340tlrr_closed
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489524836) c3340tll c3340tlr (by decide +kernel) c3340tll_closed c3340tlr_closed
theorem c3340trll_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trll.values = true := by
  decide +kernel
theorem c3340trlr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trlr.values = true := by
  decide +kernel
theorem c3340trl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753720072097) c3340trll c3340trlr (by decide +kernel) c3340trll_closed c3340trlr_closed
theorem c3340trrl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trrl.values = true := by
  decide +kernel
theorem c3340trrr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trrr.values = true := by
  decide +kernel
theorem c3340trr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752693480302) c3340trrl c3340trrr (by decide +kernel) c3340trrl_closed c3340trrr_closed
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2098897792458) c3340trl c3340trr (by decide +kernel) c3340trl_closed c3340trr_closed
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716674977) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 399428477
noncomputable def c3341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c00cf00ffc0cf30000c0c03003cc030f0
noncomputable def c3341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1003c430f1033c430cc3c0303f0c3fc303ccc
noncomputable def c3341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3341tll c3341tlr
noncomputable def c3341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f2f00c80f3230fc83fcd00f3433cd03f34c032
noncomputable def c3341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc300f0f03c303f0ccf0ef3fc8c00e03c3b0003
noncomputable def c3341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c3341trl c3341trr
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3341t⟩
theorem c3341tll_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tll.values = true := by
  decide +kernel
theorem c3341tlr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tlr.values = true := by
  decide +kernel
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3341tll c3341tlr (by decide +kernel) c3341tll_closed c3341tlr_closed
theorem c3341trl_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341trl.values = true := by
  decide +kernel
theorem c3341trr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341trr.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c3341trl c3341trr (by decide +kernel) c3341trl_closed c3341trr_closed
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 463428477
noncomputable def c3342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc33cf00cfc333f0cc3c00cf0000c330300c3c03cf0
noncomputable def c3342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40f3133cc400f1300c403310c3300ccc0f330c331
noncomputable def c3342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3342tll c3342tlr
noncomputable def c3342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e30c380f320fcc8c00e33f34c03200f34c3cd03f343332
noncomputable def c3342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0c03c3c0f0c0fc3c030c0cc333c3b00030030f0cc3
noncomputable def c3342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c3342trl c3342trr
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3342t⟩
theorem c3342tll_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342tll.values = true := by
  decide +kernel
theorem c3342tlr_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342tlr.values = true := by
  decide +kernel
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3342tll c3342tlr (by decide +kernel) c3342tll_closed c3342tlr_closed
theorem c3342trl_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342trl.values = true := by
  decide +kernel
theorem c3342trr_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342trr.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c3342trl c3342trr (by decide +kernel) c3342trl_closed c3342trr_closed
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 2) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 527428477
noncomputable def c3343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f3303cf0000c030f0033c0300c
noncomputable def c3343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0ccf0ec000ccf3200f34c03203cc8c00e
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c3343t⟩
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tl.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tr.values = true := by
  decide +kernel
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 719428477
noncomputable def c3344tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15288ed56a8000adb55aa000280076a854a2001daa00028ed56a8000a0001431528800050c0000000060152480001800000d71c600002b5c750c
noncomputable def c3344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa900edb458aa403b6d140005aad7152aa4000ec962a90003b250000000ca0400038e328154a2001d4d15288ed553454a2db554d000000ed715
noncomputable def c3344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1454038144680) c3344tll c3344tlr
noncomputable def c3344trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25150076aca015476dab280551dae91e015556ba4780550076aca000076b8e0800055ae3828aa56ab6d14055000038294540000e0a515000091e
noncomputable def c3344trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a900ed8db8aa56ab636caa900ed8bb2aa56ab62ee2a900038db945476da55a51555b6956015556dab2a51555b6aca945401da55a2a90000483
noncomputable def c3344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548288940746) c3344trl c3344trr
noncomputable def c3344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732655442757) c3344tl c3344tr
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55b63b6c01d9b6a8ed5ab5c76bad5680ed6b8e001c0018000), (unpackWindows 7 3 5 0x11548aa92a51945402a80028000), c3344t⟩
theorem c3344tll_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tll.values = true := by
  decide +kernel
theorem c3344tlr_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tlr.values = true := by
  decide +kernel
theorem c3344tl_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1454038144680) c3344tll c3344tlr (by decide +kernel) c3344tll_closed c3344tlr_closed
theorem c3344trl_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344trl.values = true := by
  decide +kernel
theorem c3344trr_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344trr.values = true := by
  decide +kernel
theorem c3344tr_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548288940746) c3344trl c3344trr (by decide +kernel) c3344trl_closed c3344trr_closed
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732655442757) c3344tl c3344tr (by decide +kernel) c3344tl_closed c3344tr_closed
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 783428477
noncomputable def c3345tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf03f3c0ccf0f33c03cf0cc3c00cf0000c0f0300c3c30cf0
noncomputable def c3345tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3330ccc33333cccc3c333f0cc0c03030cccc3300ccc
noncomputable def c3345tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3345tlll c3345tllr
noncomputable def c3345tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc703f130fc7c3f1003c700f13f333fccc0c0c403f1
noncomputable def c3345tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f343ccdcf33403cd0fc3430cd3cfc7f3f10c03730cd
noncomputable def c3345tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c3345tlrl c3345tlrr
noncomputable def c3345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c3345tll c3345tlr
noncomputable def c3345trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc80f32c3cc8cf323cf37f3cdf0f3433cdccf34c032
noncomputable def c3345trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3bc00e0303b0c0e0003b000ecfcc8ff32ffcc8c00e
noncomputable def c3345trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3345trll c3345trlr
noncomputable def c3345trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc383f0ecfc38ff0ec3c38cf0e30c3bc30e03c3bcf0e
noncomputable def c3345trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3c03cc0cf3c00cc0f33003cf0cf3
noncomputable def c3345trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c3345trrl c3345trrr
noncomputable def c3345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c3345trl c3345trr
noncomputable def c3345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c3345tl c3345tr
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3345t⟩
theorem c3345tlll_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlll.values = true := by
  decide +kernel
theorem c3345tllr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tllr.values = true := by
  decide +kernel
theorem c3345tll_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3345tlll c3345tllr (by decide +kernel) c3345tlll_closed c3345tllr_closed
theorem c3345tlrl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlrl.values = true := by
  decide +kernel
theorem c3345tlrr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlrr.values = true := by
  decide +kernel
theorem c3345tlr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c3345tlrl c3345tlrr (by decide +kernel) c3345tlrl_closed c3345tlrr_closed
theorem c3345tl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c3345tll c3345tlr (by decide +kernel) c3345tll_closed c3345tlr_closed
theorem c3345trll_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trll.values = true := by
  decide +kernel
theorem c3345trlr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trlr.values = true := by
  decide +kernel
theorem c3345trl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3345trll c3345trlr (by decide +kernel) c3345trll_closed c3345trlr_closed
theorem c3345trrl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trrl.values = true := by
  decide +kernel
theorem c3345trrr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trrr.values = true := by
  decide +kernel
theorem c3345trr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c3345trrl c3345trrr (by decide +kernel) c3345trrl_closed c3345trrr_closed
theorem c3345tr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c3345trl c3345trr (by decide +kernel) c3345trl_closed c3345trr_closed
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c3345tl c3345tr (by decide +kernel) c3345tl_closed c3345tr_closed
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 1167428477
noncomputable def c3346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc430cc0f33000f10cfc03ff0000c030f0033c0300c
noncomputable def c3346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcccf0ec00cf03f3303c8cff203f34c03203cc8c00e
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3346t⟩
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tl.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tr.values = true := by
  decide +kernel
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 95428477
noncomputable def c3347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c00cf00ffc0cf30000c0c03003cc030f0
noncomputable def c3347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f10c3c430cc3c0303f0c3fc303ccc
noncomputable def c3347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3347tll c3347tlr
noncomputable def c3347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2300cbc03203cc80fcd00fc403cd0cf343fcd
noncomputable def c3347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c30030300c0f0e33fcbcff230038cf0e
noncomputable def c3347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c3347trl c3347trr
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3347t⟩
theorem c3347tll_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tll.values = true := by
  decide +kernel
theorem c3347tlr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tlr.values = true := by
  decide +kernel
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3347tll c3347tlr (by decide +kernel) c3347tll_closed c3347tlr_closed
theorem c3347trl_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347trl.values = true := by
  decide +kernel
theorem c3347trr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347trr.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c3347trl c3347trr (by decide +kernel) c3347trl_closed c3347trr_closed
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 2) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 159428477
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c330300c3c00cf0
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31300c4033130cc40ccccffc0300c0c3303ccc
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333203f34cfcd300c803cd003c403f130334c3cd
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0333c3830030300cc30e0fcc8c00e00c380f0e
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 223428477
noncomputable def c3349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0cecf38c03cfcb00e0ccb332c3cb30e
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3349t⟩
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  decide +kernel
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 415428477
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd3330fcc03c400c3030cf000c00f03fc0f0c
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f30ec33b3cec3cb3f2c0c8332cccb00e
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 479428477
noncomputable def c3351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x343cd3f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f30ec33b3cec3cb3f2c0c8332cccb00e
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 543428477
noncomputable def c3352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cf03c33b3ce000c00ec03b0f20ccb332cfcb30e
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3352t⟩
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  decide +kernel
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 735428477
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4fcc03c4f0cffc0c0c3333cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc03330cf0ce0c3b30ecf3b3f2cccb0f2c0c8ccd0f34fcd0ccb00e
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 863428477
noncomputable def c3354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032f0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33cc3b0cecf3b3f2ffcb0f2cccbf32f3cb00e
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3354t⟩
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  decide +kernel
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 1055428477
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33c33b3ce00cf00e0c3b3f2cccb0f2003b30e
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 1119428477
noncomputable def c3356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10334ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf30ec33b3cec3cb3f2c0c8332cccb00e
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3356t⟩
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  decide +kernel
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 1183428477
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f13330fcc0fc4ff03030cf000c00f00fc0f0c
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c33b3ce30cf00ecc3b0f2ccc80f2cfc80ce
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 111428477
noncomputable def c3358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0fc3c00cf0c33c330f0000c0c0300c3c0f0f0
noncomputable def c3358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3c030c0ccf0333fcf00f3c33cf03f3c0300c
noncomputable def c3358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c3358tlll c3358tllr
noncomputable def c3358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcccf33303ccccf3330ccc3c333f0cc03330cccc
noncomputable def c3358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc730f1003c700f10c3c403f1
noncomputable def c3358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c3358tlrl c3358tlrr
noncomputable def c3358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3358tll c3358tlr
noncomputable def c3358trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd30f37c3cd0cf3403cdccfc4f3f1fcfc703cd
noncomputable def c3358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3233ccbcf320fcc80f32fcf34c032f00cb0f32
noncomputable def c3358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3358trll c3358trlr
noncomputable def c3358trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ec3cf8cf3ef3cfbc03effccb003e300f80f3e
noncomputable def c3358trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0f30033fcfbff3e0c00c33c3
noncomputable def c3358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c3358trrl c3358trrr
noncomputable def c3358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c3358trl c3358trr
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3358t⟩
theorem c3358tlll_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tlll.values = true := by
  decide +kernel
theorem c3358tllr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tllr.values = true := by
  decide +kernel
theorem c3358tll_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c3358tlll c3358tllr (by decide +kernel) c3358tlll_closed c3358tllr_closed
theorem c3358tlrl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tlrl.values = true := by
  decide +kernel
theorem c3358tlrr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tlrr.values = true := by
  decide +kernel
theorem c3358tlr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c3358tlrl c3358tlrr (by decide +kernel) c3358tlrl_closed c3358tlrr_closed
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3358tll c3358tlr (by decide +kernel) c3358tll_closed c3358tlr_closed
theorem c3358trll_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trll.values = true := by
  decide +kernel
theorem c3358trlr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trlr.values = true := by
  decide +kernel
theorem c3358trl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3358trll c3358trlr (by decide +kernel) c3358trll_closed c3358trlr_closed
theorem c3358trrl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trrl.values = true := by
  decide +kernel
theorem c3358trrr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trrr.values = true := by
  decide +kernel
theorem c3358trr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c3358trrl c3358trrr (by decide +kernel) c3358trrl_closed c3358trrr_closed
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c3358trl c3358trr (by decide +kernel) c3358trl_closed c3358trr_closed
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 175428477
noncomputable def c3359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x541d59b542a2c3766d50a8b0159b5445ac0566d52d6b0159b54000a0001030002b5c740c00000000602b0280001800000d71c60000280076a0
noncomputable def c3359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed715b560000247400038e3281b5600001436d580003715b5ac0966d52d580000281b5ac3766d50a8b0259b5445ac0966d500000003281
noncomputable def c3359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196968221524) c3359tll c3359tlr
noncomputable def c3359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d6a8012cc245ac002ab9916a806ecc2b5aa01bb30916a8012cc245aa002b30ad6a800acc201500000e080001dae382015076baa78a8a80eacc2
noncomputable def c3359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5aa000212d16a800782bb5aa000e0eca8a80ed83b45ac004ab9ad6b0012ae62a2c03aab9916b006eae6b5ac01bab9ad6a800082b
noncomputable def c3359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099090662) c3359trl c3359trr
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191853454645) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x91dae00dc03b4075000a6b8e001c0018000), (unpackWindows 10 3 5 0x2d6b22d62a2d6b5516a9515b56002a00028000), c3359t⟩
theorem c3359tll_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tll.values = true := by
  decide +kernel
theorem c3359tlr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tlr.values = true := by
  decide +kernel
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196968221524) c3359tll c3359tlr (by decide +kernel) c3359tll_closed c3359tlr_closed
theorem c3359trl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trl.values = true := by
  decide +kernel
theorem c3359trr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trr.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099090662) c3359trl c3359trr (by decide +kernel) c3359trl_closed c3359trr_closed
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191853454645) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 495428477
noncomputable def c3360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0c0303c0c003300cf0000c000f00c3c03cf0
noncomputable def c3360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34cc0d33c34c00d003c403f1000340c0d
noncomputable def c3360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c3360tll c3360tlr
noncomputable def c3360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e33cc8003e300f83c32300c83032330c80f32
noncomputable def c3360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c3f03cfc0c3c0333cf83003cc00f3c03
noncomputable def c3360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c3360trl c3360trr
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3360t⟩
theorem c3360tll_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tll.values = true := by
  decide +kernel
theorem c3360tlr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tlr.values = true := by
  decide +kernel
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c3360tll c3360tlr (by decide +kernel) c3360tll_closed c3360tlr_closed
theorem c3360trl_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360trl.values = true := by
  decide +kernel
theorem c3360trr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360trr.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c3360trl c3360trr (by decide +kernel) c3360trl_closed c3360trr_closed
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 559428477
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c333cfb300303cc803cd300c8c03e003c430cc0f3300cf0000c030f00c03003f1
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 751428477
noncomputable def c3362tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5562001daa0002b5c750c000a001daa0002800050c0000000060153480001800000d71c601558800050c
noncomputable def c3362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aaa03b6d162a98003b252aaa03b6d1400000ed7155562001d4d000000032810000e38ca04aa98003b25
noncomputable def c3362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1458275644724) c3362tll c3362tlr
noncomputable def c3362trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac5401dab380550076ace9c5401dab3ab15000099eac540000e080001dae3829c5400026780551dae99e
noncomputable def c3362trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aaa03b636e2aa80038db2aaa03b636caa980ed8bb9c5476dab5ab151db6ad68aa6000120caaa80038db
noncomputable def c3362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22848170710) c3362trl c3362trr
noncomputable def c3362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3362tl c3362tr
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed700ed6b8e001c0018000), (unpackWindows 11 3 5 0x11554aaac5532aa6aac5538d62a9c5402a80028000), c3362t⟩
theorem c3362tll_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362tll.values = true := by
  decide +kernel
theorem c3362tlr_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362tlr.values = true := by
  decide +kernel
theorem c3362tl_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1458275644724) c3362tll c3362tlr (by decide +kernel) c3362tll_closed c3362tlr_closed
theorem c3362trl_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362trl.values = true := by
  decide +kernel
theorem c3362trr_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362trr.values = true := by
  decide +kernel
theorem c3362tr_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22848170710) c3362trl c3362trr (by decide +kernel) c3362trl_closed c3362trr_closed
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3362tl c3362tr (by decide +kernel) c3362tl_closed c3362tr_closed
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 815428477
noncomputable def c3363tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf03f3c0ccf0f33c03cf0cc3c00cf0000c3f0300c3c30cf0
noncomputable def c3363tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3330ccc33333cccc3c333f0cc0c03030cccc3300ccc
noncomputable def c3363tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3363tlll c3363tllr
noncomputable def c3363tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc403f1c0fc4c3f1fc0c400f13f333fccc3c0c700f1
noncomputable def c3363tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf37f0cd3f337fccdfc037ff0dccfc4f3f1fcfc4f0cd
noncomputable def c3363tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3363tlrl c3363tlrr
noncomputable def c3363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c3363tll c3363tlr
noncomputable def c3363trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32f3cc8c03203ccb0f32ccf34f3cd30f37c3cd0cf37f3cd
noncomputable def c3363trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfbf03e3f0fbfc3e300fbc03ecfcc8ff32ffcc8f03e
noncomputable def c3363trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3363trll c3363trlr
noncomputable def c3363trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf83f3ecfcf8ff3ec3cf8cf3e3ccfbf33e03cfbcf3e
noncomputable def c3363trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3fc3ccfcf3fc0cfff333c3cffcf3
noncomputable def c3363trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3363trrl c3363trrr
noncomputable def c3363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c3363trl c3363trr
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3363t⟩
theorem c3363tlll_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tlll.values = true := by
  decide +kernel
theorem c3363tllr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tllr.values = true := by
  decide +kernel
theorem c3363tll_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3363tlll c3363tllr (by decide +kernel) c3363tlll_closed c3363tllr_closed
theorem c3363tlrl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tlrl.values = true := by
  decide +kernel
theorem c3363tlrr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tlrr.values = true := by
  decide +kernel
theorem c3363tlr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3363tlrl c3363tlrr (by decide +kernel) c3363tlrl_closed c3363tlrr_closed
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c3363tll c3363tlr (by decide +kernel) c3363tll_closed c3363tlr_closed
theorem c3363trll_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trll.values = true := by
  decide +kernel
theorem c3363trlr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trlr.values = true := by
  decide +kernel
theorem c3363trl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3363trll c3363trlr (by decide +kernel) c3363trll_closed c3363trlr_closed
theorem c3363trrl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trrl.values = true := by
  decide +kernel
theorem c3363trrr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trrr.values = true := by
  decide +kernel
theorem c3363trr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3363trrl c3363trrr (by decide +kernel) c3363trrl_closed c3363trrr_closed
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c3363trl c3363trr (by decide +kernel) c3363trl_closed c3363trr_closed
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 1135428477
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc8cfcd300c8c3cd3033403cd03f3400f1033303ccc0c03000300c3c00cf00c33003f1
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc3ff3cf3cf30f30f3cc33f3cc0cc0f3e33cf8033e0fcc8c03e30cf830f3
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 2) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 2) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 2) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 127428477
noncomputable def c3365tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33970000b54739c0002d51d970000b54ce72001d0d0b9c80074347672001d0d005c9db343473b2001d0d000280076a0cb9c001ecb0002800040c000000006000003607180000ad81d0332ec8007434
noncomputable def c3365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e5c03b72e5d9700edcb9739c03b72e400040e3281000003b60572e700edcb9015c76cdb61d9700076d8ce5c001db632e700076d8015c76c2d51ce700076d82e5c001db600000003281
noncomputable def c3365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796448971604) c3365tll c3365tlr
noncomputable def c3365trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x541db0a9ece500002a79ceb0000a9e000076c0e09ceb0000382cbac0000e09d940000a9e000ad9b72e5d9c80edcb9ce7203b72e72ec80edcb9017203b72e5cec80edcb92e7203b72e40540000382
noncomputable def c3365trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x739c0055d6f2e7001575b765c03add6c002b6157232e5c03add6f39700eb75bce720055c8cb9c801572376720055c8dcec80157232bac03b6708b9400edacecbb20055c8c05c9db5723
noncomputable def c3365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3499056199094) c3365trl c3365trr
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545228041401) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed99db001dad81c0038000), (unpackWindows 14 3 5 0x339cbb392e739765cec80b9ce5cecb8b9765ce739c02b80028000), c3365t⟩
theorem c3365tll_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365tll.values = true := by
  decide +kernel
theorem c3365tlr_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365tlr.values = true := by
  decide +kernel
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796448971604) c3365tll c3365tlr (by decide +kernel) c3365tll_closed c3365tlr_closed
theorem c3365trl_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365trl.values = true := by
  decide +kernel
theorem c3365trr_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365trr.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3499056199094) c3365trl c3365trr (by decide +kernel) c3365trl_closed c3365trr_closed
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 2) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545228041401) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 191428477
noncomputable def c3366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0c0330ff000c00f033c0c0c
noncomputable def c3366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3730dc33700d03c43f1003430d
noncomputable def c3366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3366tll c3366tlr
noncomputable def c3366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc8f32c3c833200cb03230cb332
noncomputable def c3366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c3366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3366trl c3366trr
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3366t⟩
theorem c3366tll_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tll.values = true := by
  decide +kernel
theorem c3366tlr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tlr.values = true := by
  decide +kernel
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3366tll c3366tlr (by decide +kernel) c3366tll_closed c3366tlr_closed
theorem c3366trl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trl.values = true := by
  decide +kernel
theorem c3366trr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trr.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3366trl c3366trr (by decide +kernel) c3366trl_closed c3366trr_closed
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 255428477
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fecff8cc3cfcb03e0ccb332c3cb33e
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 447428477
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc3c30ccc03c4ff03030cf000c00f00fc030c
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3ccfb0fecff83f2cfc80f20ccb332c3cb03e
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 511428477
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc343cd3f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f33ec3fb3fec3cb3f2c0c8332cccb03e
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 575428477
noncomputable def c3370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecccb0f2cfcb33e
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3370t⟩
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  decide +kernel
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 767428477
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd003c403f10c3303f0c3fc303ccc0c0303ff03ffc0f0f0000c030f0033c0f00c
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf30c3cc0cf303cfbcff2300f8cf3ef0fc80f3230fc8c03203f343fcdf00c8cff2
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 2) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 2) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 2) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
