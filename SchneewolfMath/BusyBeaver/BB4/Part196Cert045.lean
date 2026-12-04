import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3302M : Machine 4 := unpackMachine4 15323847457
noncomputable def c3302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c4fc310fcf0ff3c3c0c4fc3c0ccf0f03c000c0303c0f0f0f33c
noncomputable def c3302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4fff13f3c7fcf13cfc400f13c3c4ff313ccc7f331ffcc7f0f1
noncomputable def c3302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c3302tll c3302tlr
noncomputable def c3302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338fcce0fc3830ce3c338030e0cc3803f2000c80c32030380f0e
noncomputable def c3302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc3f33003fc30ff0c0cc3c333cf383fce3ff383333
noncomputable def c3302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3302trl c3302trr
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3302t⟩
theorem c3302tll_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302tll.values = true := by
  decide +kernel
theorem c3302tlr_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302tlr.values = true := by
  decide +kernel
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c3302tll c3302tlr (by decide +kernel) c3302tll_closed c3302tlr_closed
theorem c3302trl_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302trl.values = true := by
  decide +kernel
theorem c3302trr_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302trr.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3302trl c3302trr (by decide +kernel) c3302trl_closed c3302trr_closed
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 2) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 14111063457
noncomputable def c3303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031f0c7cf000c3c3033c3c3c
noncomputable def c3303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd003700d0334ccd
noncomputable def c3303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3303tll c3303tlr
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33ff33f30fc33f3cfccce3fcbff20fcbfcd03cb0f2cfcbcce
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3303t⟩
theorem c3303tll_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tll.values = true := by
  decide +kernel
theorem c3303tlr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tlr.values = true := by
  decide +kernel
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3303tll c3303tlr (by decide +kernel) c3303tll_closed c3303tlr_closed
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 14111079457
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0fcb3cdc3c43cd3f37c3cf0c7cf000c0cf030f00f1
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffcfc0ffc3fc33fccfccce3fcbff2f338f3f
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 14111103457
noncomputable def c3305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ff0f0f3f3c33c3cf000c3c30fcc0ff0
noncomputable def c3305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3c7ff10037f3100c7c310cc40f1
noncomputable def c3305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3305tll c3305tlr
noncomputable def c3305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8fcdff340f23337ccd0c34f0dfc343cd
noncomputable def c3305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cfff3f33fcc3ff338fceff3833f
noncomputable def c3305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3305trl c3305trr
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3305t⟩
theorem c3305tll_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tll.values = true := by
  decide +kernel
theorem c3305tlr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tlr.values = true := by
  decide +kernel
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3305tll c3305tlr (by decide +kernel) c3305tll_closed c3305tlr_closed
theorem c3305trl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trl.values = true := by
  decide +kernel
theorem c3305trr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trr.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3305trl c3305trr (by decide +kernel) c3305trl_closed c3305trr_closed
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 14111135457
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3f0fc8cce0ff4ffdfff7cce
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 14111143457
noncomputable def c3307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7c3c00c0cf0f3c3c31
noncomputable def c3307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfccce3ff7ffd0fcbcce
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3307t⟩
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  decide +kernel
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 14111151457
noncomputable def c3308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffcce0fc8cce0cfcffd03c43fdf0f003033c3cf0f0c7ffd
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3308t⟩
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  decide +kernel
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 14111159457
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff7c3c00c0cf0f3c3c31
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33f0fc8ccef338f3f
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 14111175457
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c40f13ff3cfc0ff3ffcf0f0ff0ffc3cf000c0cf00fc0cfc
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cffcce0cfff3f0fc8ffdfff7cfdf0f4cfd0ff4cce
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 14111183457
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7ff0f0f3cf000c0cf03fc3cfc
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcfc3f23338ffdf3f43fdfff7cce
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 14111199457
noncomputable def c3312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f0fcfc3f0f03c000c0f0f0fc3c3f03c
noncomputable def c3312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff7f0fd0cff7f03dfcff3f031003c4f0fd
noncomputable def c3312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3312tll c3312tlr
noncomputable def c3312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffccfc30ff0ccfc03f23c33bf0ce3ccfff0ff
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3312t⟩
theorem c3312tll_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tll.values = true := by
  decide +kernel
theorem c3312tlr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tlr.values = true := by
  decide +kernel
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3312tll c3312tlr (by decide +kernel) c3312tll_closed c3312tlr_closed
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tr.values = true := by
  decide +kernel
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 14117447457
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef3f80f100c3c3cf0c43f2
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 14120711457
noncomputable def c3314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33fcc3ef0f8cfe03c7c0d00c3c3cf0c43f2
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3314t⟩
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  decide +kernel
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 14120799457
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccfef3f8cff03c7c3d00c3c3cf0c43f2
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 14187847457
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cf1f3c7c3100c3030f0f00f1
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 14315847457
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c3c3cf0c70f1
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffcfeffcbc3e33f8c03
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 14379847457
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c3c3cf0c70f1
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003f0f8cfef3fb003
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 14507847457
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff0f8cfef3f80f1f0cbc3c00c0c3cf0c43f2
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 14635847457
noncomputable def c3320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff0f8cfef3fbc320fcbc3100c3c3c03c4c3e
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3320t⟩
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  decide +kernel
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 14891847457
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 14955847457
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 15019847457
noncomputable def c3323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3323t⟩
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  decide +kernel
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 15275847457
noncomputable def c3324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3324t⟩
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  decide +kernel
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 15339847457
noncomputable def c3325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfef0cfc320fcbc3100c3c3c03c7c3e
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3325t⟩
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  decide +kernel
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 14127079457
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cdf0f3c3100c0c30f0c00f1
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccff33fbcfecfc8ff2ffc803f
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 14127159457
noncomputable def c3327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fc8cfef3f80f133f7c3c00c3c30f0c7cfd
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3327t⟩
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  decide +kernel
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 14127199457
noncomputable def c3328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c3328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3328tl c3328tr
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3328t⟩
theorem c3328tl_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tl.values = true := by
  decide +kernel
theorem c3328tr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tr.values = true := by
  decide +kernel
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3328tl c3328tr (by decide +kernel) c3328tl_closed c3328tr_closed
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 14133471457
noncomputable def c3329tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79c56b4d401e7bdaeac000380afecc01e6b5ad350079af6bab000000000600079800048c000e08aeac0079c76bab0
noncomputable def c3329tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cd2bdeeb80f34ed7bae03cd208eeb80f34ad7bae00000b5aeb60000456bad801fa0046b80f34c57bae0
noncomputable def c3329tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32729642196) c3329tlll c3329tllr
noncomputable def c3329tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79c7756250000b5d6c740004575b1d01e6bdd589400000032813cd3bdeeb80003ed6baf83cd20000a040002d75281
noncomputable def c3329tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa00170f4f34c76bc2d3cd3bdaf0b4f34822bc2d3cd2b5af0b4f34c56bc2d3cd3b5af0b4f34af6bc2d
noncomputable def c3329tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32731780645) c3329tlrl c3329tlrr
noncomputable def c3329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044959967968) c3329tll c3329tlr
noncomputable def c3329trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x269c022bdae9a70b5af6ba69c456bdae9a71b5af6b8fdc0000896000e08d59d400000653820000ba94e0807980057a6
noncomputable def c3329trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a70bdef6ba69c6d7bdae9a7008ef6ba69c2d7bdae9a711daf6ba69c6f6bdae9a7000476ba69c457bdae
noncomputable def c3329trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653265771950) c3329trll c3329trlr
noncomputable def c3329trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7600115d601fcbdad75807f476b5d601fdbdad75800b6d6b5d69a71bdef6b800b2d6b5d6002d15ad75800b022b5d6
noncomputable def c3329trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb5d665cf366f7b5d6000e000e65cf362f7b5d63cd915ed758f366d7b5d63cd808ed758f36477b5d6
noncomputable def c3329trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045335356886) c3329trrl c3329trrr
noncomputable def c3329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653291003310) c3329trl c3329trr
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054302029) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1bdee3bdaf7b0477b5ee2bdad7b5aea00477b5c76b5ed608af6b5c56b5ad600140018000), (unpackWindows 5 3 5 0xfd01e679a40038000), c3329t⟩
theorem c3329tlll_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tlll.values = true := by
  decide +kernel
theorem c3329tllr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tllr.values = true := by
  decide +kernel
theorem c3329tll_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32729642196) c3329tlll c3329tllr (by decide +kernel) c3329tlll_closed c3329tllr_closed
theorem c3329tlrl_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tlrl.values = true := by
  decide +kernel
theorem c3329tlrr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tlrr.values = true := by
  decide +kernel
theorem c3329tlr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32731780645) c3329tlrl c3329tlrr (by decide +kernel) c3329tlrl_closed c3329tlrr_closed
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044959967968) c3329tll c3329tlr (by decide +kernel) c3329tll_closed c3329tlr_closed
theorem c3329trll_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trll.values = true := by
  decide +kernel
theorem c3329trlr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trlr.values = true := by
  decide +kernel
theorem c3329trl_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653265771950) c3329trll c3329trlr (by decide +kernel) c3329trll_closed c3329trlr_closed
theorem c3329trrl_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trrl.values = true := by
  decide +kernel
theorem c3329trrr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trrr.values = true := by
  decide +kernel
theorem c3329trr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045335356886) c3329trrl c3329trrr (by decide +kernel) c3329trrl_closed c3329trrr_closed
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653291003310) c3329trl c3329trr (by decide +kernel) c3329trl_closed c3329trr_closed
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 2) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054302029) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 14133479457
noncomputable def c3330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdf0c40f1c3c73fc3ff3c3c00c0c300ff3ffc
noncomputable def c3330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe00ff03f3fcbff2f3343f2cfc8cfe
noncomputable def c3330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3330tl c3330tr
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3330t⟩
theorem c3330tl_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tl.values = true := by
  decide +kernel
theorem c3330tr_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tr.values = true := by
  decide +kernel
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3330tl c3330tr (by decide +kernel) c3330tl_closed c3330tr_closed
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 14133511457
noncomputable def c3331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3f3c00c00f0f0f00fc
noncomputable def c3331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037ff13037cf1f0c7f3103c43f1
noncomputable def c3331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3331tll c3331tlr
noncomputable def c3331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc803e30f8fcdfc34ccdf337fcd
noncomputable def c3331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffcfe3cfbf3e33f8ffe
noncomputable def c3331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3331trl c3331trr
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331tll_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tll.values = true := by
  decide +kernel
theorem c3331tlr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tlr.values = true := by
  decide +kernel
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3331tll c3331tlr (by decide +kernel) c3331tll_closed c3331tlr_closed
theorem c3331trl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331trl.values = true := by
  decide +kernel
theorem c3331trr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331trr.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3331trl c3331trr (by decide +kernel) c3331trl_closed c3331trr_closed
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 14133559457
noncomputable def c3332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3fbc3f0fc8cfdf3f4cfef0c4ffcfff3c3c00c3c300ff00f1
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3332t⟩
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  decide +kernel
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 14133599457
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3c33f0ffc
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef3f43f233f8cff
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 14136671457
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3de378e13beb78dd91400380b78e1000f78af0f4efade378b1000e02af0f4efa80b7645000178cca04ef480002810000000ca0407796f1acc00000000600077800048c01df1bc6b30efa80b78b1
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe000de5c003de337977d585bc6f78077c6f15d67d580016f79f5646f1bde01f11bc6eb807c0005bae01f05bc6eb800046f199e00011994e0800016f199e01de001569807796f15d6
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6e02def19c6f12de200140018000), (unpackWindows 4 3 5 0x3bea03bc0038000), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 14136679457
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdf0c40f100c0c3cf0f30f1
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccfecfc8ff2ffcbcfe
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 14136711457
noncomputable def c3336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfffe0c3fc0f3e0ff3403f23c3fbfff1033c7f3f1fc0c400303c0f0ff3c003c433cd
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3336t⟩
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336t.values = true := by
  decide +kernel
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 14136751457
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33ffffd0fc8cfe03c43fd00c3c3cf0c4ffd
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 14136759457
noncomputable def c3338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fc8cfef3f83fd3ff7c3100c3c3c03c7ffd
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3338t⟩
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  decide +kernel
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 14136799457
noncomputable def c3339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fdfc0f7f031003c4f0fd3cff3f0fc0cff3f03c000c0f03c3c3f3f3fc
noncomputable def c3339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc30ff3c3fcf0fefcff403f2fc3f833ff
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3339t⟩
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tl.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339tr.values = true := by
  decide +kernel
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 2) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 14139871457
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdfd4e0a73e000058edde6000f9b67398003e6dbce6000f9b400000653820000000ca0407d80adbfc3c520000a06f3d80001800000000060273d800018001e20001230fbb8005c35
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37798000dbf000e56ff75e7398000dafdde6002e7c80038003897bce600036bcfbb800f9e29ce6002e7c807880056a6ddf00001e5800015bfa9e000e02b7f1af39800b9f2
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246458406286) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15bf015a00140018000), (unpackWindows 8 3 5 0x1f67ddf779de739ce603c40038000), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246458406286) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 14139879457
noncomputable def c3341tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc630000f0b4f798005a350000000ca0674c0003c2da630000f0b4077800048c01ee02b67b318580001800000000060298580001809d1e0000600ef48000281
noncomputable def c3341tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003797000e56eef1e98c000058fc630000163ef3a000079701de0015a9800380addbe00000194e080003771382000056ee27a74c000058f
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245384678461) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15bb015a00140018000), (unpackWindows 9 3 5 0x6318a6313a6007bde743de603bc0038000), c3341t⟩
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tl.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tr.values = true := by
  decide +kernel
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245384678461) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 14139911457
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0df337ff103c7cf1f037ffcf0c7f3c00c3c3cf3f3f31
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffef3f83fefffbf3e03fbc3e0fc8c3e3cf8cfe
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 14139951457
noncomputable def c3343tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3eea0016eb4ef480002810000000ca0407db62baf400000000600077800048c01f602aebd007de62baf4
noncomputable def c3343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de0015698000157d99e000115f66780002fb33823eeadcc6eb4fbae731bad00000194e0b75b8000696
noncomputable def c3343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080857140141) c3343tll c3343tlr
noncomputable def c3343tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf15f773c0038003797000e55f773c003b62beee3eeadce6378fbae7398de000f98afbb8fba800d8de01f6dcc575807de7315d6dd6f9ce731b75b800dcc6dd6e06e731b75bb739cc601f606c5758fba81b98de
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940228286) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x115f4abee7396e7206e7398b73103620037315b62b015600140018000), (unpackWindows 5 3 5 0xfb3eea03bc0038000), c3343t⟩
theorem c3343tll_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tll.values = true := by
  decide +kernel
theorem c3343tlr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tlr.values = true := by
  decide +kernel
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080857140141) c3343tll c3343tlr (by decide +kernel) c3343tll_closed c3343tlr_closed
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tr.values = true := by
  decide +kernel
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940228286) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 14139959457
noncomputable def c3344tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce72000f2b4f798005ab50000000ca0675c8003cadae72000f2b4077800048c01ee02b67b3395800018000000000602b9580001809d5e0000600ef48000281
noncomputable def c3344tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003797000e56eef1eb9c800058fce72000163ef3a800079701de0015a9800380addbe00000194e080003771382000056ee27a75c800058f
noncomputable def c3344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245518896317) c3344tl c3344tr
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15bb015a00140018000), (unpackWindows 9 3 5 0x6739ae733ae407bde753de603bc0038000), c3344t⟩
theorem c3344tl_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tl.values = true := by
  decide +kernel
theorem c3344tr_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344tr.values = true := by
  decide +kernel
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 2) c3344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245518896317) c3344tl c3344tr (by decide +kernel) c3344tl_closed c3344tr_closed
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 14139999457
noncomputable def c3345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03c7c3df3f7ffc00c3c3cf3f3c31
noncomputable def c3345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe33fbcfe0ffbffe
noncomputable def c3345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3345tl c3345tr
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3345t⟩
theorem c3345tl_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345tl.values = true := by
  decide +kernel
theorem c3345tr_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345tr.values = true := by
  decide +kernel
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3345tl c3345tr (by decide +kernel) c3345tl_closed c3345tr_closed
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 14143063457
noncomputable def c3346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbccd03cbc0dc3c700d3337c3100c703133f0030f0c3c3cf3f00f1
noncomputable def c3346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3fff3fbff233fb3f2f3c83f23fc8c3f
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3346t⟩
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346tl.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346tr.values = true := by
  decide +kernel
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 14143095457
noncomputable def c3347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83f233f8cff03c7cfcf0c7c3c00c0c3c33f3c0d
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3347t⟩
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  decide +kernel
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 14143103457
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3c7ff10037f31fff0031f0c40f1
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f37fcd03c8ccd0c34f0dfc37ccd
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffcc3ff3f8ffefff8f3f
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 14143111457
noncomputable def c3349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c40f1f034cfc00c0c3cf0f3cfc
noncomputable def c3349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3349t⟩
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  decide +kernel
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 14143135457
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfef3f43f233f8cff
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 14143143457
noncomputable def c3351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83fff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3351t⟩
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  decide +kernel
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 14143175457
noncomputable def c3352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83fff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3352t⟩
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  decide +kernel
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 14143183457
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f1f3f0ffc00c3c3c33f3ffc
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0fc8cfe0ff4ffdfff7cfe
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 14143191457
noncomputable def c3354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83fff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3354t⟩
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  decide +kernel
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 14143199457
noncomputable def c3355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3355t⟩
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  decide +kernel
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 14149447477
noncomputable def c3356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f133c7cf103f30fc00c3030f0f00f1
noncomputable def c3356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffcef00ccff0f3b3ce3fcbff23038fce
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3356t⟩
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  decide +kernel
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 14155847477
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cbc320fcb0f133c7c3c00c303003c7cf1
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce300fc030f3b3ce00380cec338fce
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 14159047477
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c7c32f0f00f100c303030f30f1
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf3bc03
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 14165447477
noncomputable def c3359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c4ff3cffcf000f1fc0f00f3c000c3c0303c0f03f3c
noncomputable def c3359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3cefc00c30fffcfc833ce00fc833f23cfc8f3ce
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3359t⟩
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tl.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tr.values = true := by
  decide +kernel
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 14171847477
noncomputable def c3360tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7c0f778ec01f17dde3b007c6efbbd001f001eef4007c3afbbd001f1475e3b0fdc007bbb03f70ebeeec0079800058c0000000060167400001803f71ba3aec0fdc6efbbb0
noncomputable def c3360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5f743820000ef50e08000006538201fb7ddf784f3580003820001ba50e080038f77de101fa3ddf784003d1d7de10000000ca066b38003da101fb475f784003df77de1
noncomputable def c3360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33401924600) c3360tll c3360tlr
noncomputable def c3360trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf88bafb65e3e23bbed978f88ee8e65e01f17db1d18003ee8ef4e3e2201ed9780798f7472e01f14731d180006efba1e3cd601ee8780003afba1e0001477a87807c0f6c746
noncomputable def c3360trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3eefbc53000f477b14c003df74c5301fb7db30ec0038f74c53000eebef14c003800399701fb47330ec003eefba76000fb63bb88003bafba769ace000100c07e8f6cc3b
noncomputable def c3360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 999878370) c3360trl c3360trr
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100092446) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1477b77dbafb00f77ddc7bbd1d7bee83dd37475f6c1ed947300018000), (unpackWindows 7 3 5 0x3f407c00f33cd7359c0038000), c3360t⟩
theorem c3360tll_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tll.values = true := by
  decide +kernel
theorem c3360tlr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tlr.values = true := by
  decide +kernel
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33401924600) c3360tll c3360tlr (by decide +kernel) c3360tll_closed c3360tlr_closed
theorem c3360trl_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360trl.values = true := by
  decide +kernel
theorem c3360trr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360trr.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 999878370) c3360trl c3360trr (by decide +kernel) c3360trl_closed c3360trr_closed
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100092446) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 14187847477
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f3c7c3203c4030c0c3c3c33c7c3e
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 14191047477
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc03f0c8cf1f3c7c3c00c303003c43f2
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 14197447477
noncomputable def c3363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3ffc03c4cfcf3f03f000c3030f0f03fc
noncomputable def c3363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc0333fbcfef0c83f2f0f83fe
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3363t⟩
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tl.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tr.values = true := by
  decide +kernel
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 14203847477
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cf1f3c7cfc00c3030f0f3ffc
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc0333fc3fef0f8cfef3f8ffe
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 14207047477
noncomputable def c3365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2f3c7c3203c4ffcfff0cf1f3f00fc33f0c3c00c3030f0f03fc
noncomputable def c3365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff00cffefffbcfef0f8cfe0ff83c3
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3365t⟩
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tl.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tr.values = true := by
  decide +kernel
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 14210255477
noncomputable def c3366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f13337ccdf0f303100c3c30c0f00f1
noncomputable def c3366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccffcfc8ff233cbcf20fcbff2
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3366t⟩
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  decide +kernel
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 14210263477
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2c034ccdf33703103c7c3c00c3c3000c70f1
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3fcfc8ff233cbcf20fcbff2
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 14210279477
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3203370cd333703103c7c3000c0c30f0f30f1
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc03fc0ffc3f3fcbff2f3c83f2cfcbc03
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 14210295477
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cc0c433c00c3c30f0f0f3c
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc03f0ffcf2f337c3233c83f2
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 14210303477
noncomputable def c3370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x167a8003b3d000168da474077da5262d3bd63b4a47400032d228100011b48a04000499691d59d00000a04077c9968c801df68da320077800058c00000000600f57800018001de01da3200000003281
noncomputable def c3370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xecb49e5c003c6d2797000e000de5deb3800040359ea0001e5c0038ed279700016914e08ef5800038200000194e08003c6d1b3d000e3b46cf4003b2d1b3d7ace01da555eb38005aa2
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017432893) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a36932c01da36932d21da5694a368b2d11da329300018000), (unpackWindows 6 3 5 0x167a80ef3bd6f59c0038000), c3370t⟩
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 2) c3370tl.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 2) c3370tr.values = true := by
  decide +kernel
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 2) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017432893) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 14210335477
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fc8cf2f3cbc03f3f40f133f7c3c00c3c30c0c7c32
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 14210359477
noncomputable def c3372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fc8cf2f3cbc03f3f40f133f7c3c00c3c30c0c7c32
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3372t⟩
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  decide +kernel
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 14274247477
noncomputable def c3373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cff2ffcbc030fcb032f0c80f100c3c3cc3c73f2
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3373t⟩
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  decide +kernel
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 14338247477
noncomputable def c3374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00fff2000fc03cfcbc320fc80f100c3c3cc3c4ff2
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3374t⟩
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  decide +kernel
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 14466247477
noncomputable def c3375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f00c0f100c0c3cf0f3c32
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3375t⟩
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  decide +kernel
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 14530263477
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdf0cbc0dc034c0d333703103c7c3c00c3c3000c70f1
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3f23fcbcf2c3c8cf20fcbff2
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 14530271477
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034c0df0370f100c3c3c03c400d
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcff2f0c83f2cfcbff2
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 14530295477
noncomputable def c3378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff30cbc320fc80f13034c3c00c003cf0f3c0d
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3378t⟩
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  decide +kernel
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 14530303477
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x148d247400046922813bd60022474000499491d01df48d2320000000328100000000600077800058c01df26523200003292281
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1a49e5deb38000403000e000de5c003b2927973bd60000e080000065382000e89328f4003b291a3d000f1a468f40005245382
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079160877) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148d24ca46926524044a348b291449800200018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079160877) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 14530319477
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de04470d4003c717c3d00011c20a0400ac7178e00000000ca04ef5800891d002a88c6380ef680088c801f60446380077c638ba000000000600077800058c01df78e2e8000ac6318e0
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de0449abc003a238dbf000118e2a7c0038003797000f1c21e5c00062f8a9f000118e100c00061053827ace000100cef5800038200018bc7154003a231c6d00000194e080005e38403
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73604181) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178e231c4717c5e318c511881118e1000200018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73604181) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 14530335477
noncomputable def c3381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff3f7c320fc8c3df0f7c3c00c3c3003c4cfd
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3381t⟩
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  decide +kernel
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 14530351477
noncomputable def c3382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00cc3d00c3c3c03c7c3d
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3382t⟩
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  decide +kernel
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 14530359477
noncomputable def c3383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00cc3d00c3c3c03c7c3d
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3383t⟩
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  decide +kernel
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 14530399477
noncomputable def c3384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fcbc0303fcc3df0f7c3c00c0c3c03c7c32
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3384t⟩
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  decide +kernel
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 14597447477
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f133c7cf103f30fc00c3030f0f00f1
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff3bc03f0383ce3fcbff2303b3ce
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 14603847477
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fcb0f100c3c3c03c4032
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcc0effc800ec03bc0e
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 14607047477
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fcc0ef03b00330cbc3200c3c3c03c43f2
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 14613447477
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff0fc8c0ef0380f130c8c3c00c003cf0f3c32
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 14619847477
noncomputable def c3389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff303bc0e300fc320fc80f100c3c3c00c800e
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3389t⟩
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  decide +kernel
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 14635847477
noncomputable def c3390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef00fc3200c3c3c03c43f2
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3390t⟩
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  decide +kernel
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 14639047477
noncomputable def c3391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef00fc3200c3c3c03c43f2
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3391t⟩
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  decide +kernel
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 14645447477
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff0fc8c3ef0fbcfc03c40fc00c3c3c33f3c32
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 14651847477
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c3c3cf3f00f1
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc0333fcffe33fbcfe0ffbffe
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 14655047477
noncomputable def c3394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303ffc320fcbc3c00c0c3c03c4c3e
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3394t⟩
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  decide +kernel
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 14658255477
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3c00c3c30c0f00f1
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcbc03
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 14658263477
noncomputable def c3396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb00d3337ccd00c40f100c3c30f0f30f1
noncomputable def c3396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3fcbff2c3c83f2cfcbc03
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3396t⟩
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  decide +kernel
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 14658279477
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80cdc334ccdf0f00f100c0c30f0c30f1
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff00c03fcfc8ff2ffcb03f
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 14658295477
noncomputable def c3398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f3c03c433c00c3c30f0f0f3c
noncomputable def c3398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fc3f2f0c8cf2f3cbc03
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3398t⟩
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  decide +kernel
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 14658303477
noncomputable def c3399tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x623891d01de0be18b4000331228100011c48a04000619891d01df8662320077e2388c800000000600077800058c7aea0002e800000003281
noncomputable def c3399tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c7127973bd60022a7deb38000403000e000de5c003b3127973bd60000e080000065382000ecc470f4003c711c3d3bd6005f1540006245382
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039191101) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbe311c6198002f1c49989471166237c300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3399t⟩
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tl.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tr.values = true := by
  decide +kernel
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039191101) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 14658319477
noncomputable def c3400tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd60056d34003d631b650000000ca0407782b1b35000118c6d34009d6318d801f20ac6361eb98000aa000000000600077800058c002718c6360ef680158d8
noncomputable def c3400tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7782b66af000f58db2fc00380037973bd6002267c000463699f0001642100c00046c840300000194e09eb380004030000842100c0004636403
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973579650) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231b0015056358c6318c6c8b21084200018000), (unpackWindows 4 3 5 0x1de77ac0038000), c3400t⟩
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400tl.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400tr.values = true := by
  decide +kernel
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973579650) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 14658335477
noncomputable def c3401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0330fccfdf3f7c3c00c3c3003c7c32
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3401t⟩
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  decide +kernel
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 14658359477
noncomputable def c3402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcbc0330fccfdf3f7c3c00c3c3003c7c32
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3402t⟩
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  decide +kernel
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 14786255477
noncomputable def c3403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3c00c3c30c0f00f1
noncomputable def c3403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcff2f0c83f2cfcbff2
noncomputable def c3403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3403tl c3403tr
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3403t⟩
theorem c3403tl_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tl.values = true := by
  decide +kernel
theorem c3403tr_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tr.values = true := by
  decide +kernel
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3403tl c3403tr (by decide +kernel) c3403tl_closed c3403tr_closed
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 14786263477
noncomputable def c3404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb00d3337ccd00c40f100c3c30f0f30f1
noncomputable def c3404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33fcff2c3c83f2cfcbff2
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3404t⟩
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  decide +kernel
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 14786279477
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0f00f100c0c30f0c30f1
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fcbc33
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 14786295477
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0ffcf2f0c8cf20fc8ccdfcf00f10cf0030f0c3c3c3cf3ccd
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 14786303477
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x499691d000168da47400032d228100011b48a04ef5807491d01df265a320077da368c800000000601674800018001de00016300000003281
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b2d2797000f1b49e5c0005a453827ace000120c0038003797000f1b46cf4ef5800038201de3a498b4003d24cb3d000ecb46cf40000065382
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2109768481317) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168da4cb00748da4cb4874946d165a349300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 2) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 2) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 2) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2109768481317) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 14786319477
noncomputable def c3408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf37f0cd0cf3400f1fffc0f03c3c3343ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c3408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fcff3fffcfc0f3f3ccfff33f0fcfc0f3300fcbf033fff340fcd0ff34ffcdfc0c8333f
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3408t⟩
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 2) c3408tl.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 2) c3408tr.values = true := by
  decide +kernel
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 2) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 14786335477
noncomputable def c3409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc320fcbc3303c4cfd00c3c30f0f3cfd
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3409t⟩
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  decide +kernel
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 14786359477
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc320fcbc3303c4cfd00c3c30f0f3cfd
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 14853447477
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbc3100c303cf0f00f1
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcccecfc8ff2ffcbcce
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 14859847477
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cbc320fc80f100c3c3cf0c70f1
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcceffcb00e3338c33
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 14875847477
noncomputable def c3413tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33103823bd602da078000006538201eb6832784ef5800038200013b40e0807ac1939d901eac9ce765674800028100000000600077800058c0000000ca0407ace739d9
noncomputable def c3413tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ce76ac3000f0662b0c0038003797000f39ced59eb38000483000ec9dab0c003da0cc3e000f064ed59eb38005b26000139da078000419881e01de5b418b8003b273b56
noncomputable def c3413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52914206) c3413tl c3413tr
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x833139d993b00b69ce6c9ce0c996d0b41800140018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c3413t⟩
theorem c3413tl_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tl.values = true := by
  decide +kernel
theorem c3413tr_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413tr.values = true := by
  decide +kernel
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 2) c3413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52914206) c3413tl c3413tr (by decide +kernel) c3413tl_closed c3413tr_closed
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 14885447477
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfef3fbc3303c7c3200c3c3cf0c43f2
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 14891847477
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfe03c7c3200c3c3cf0c43f2
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 14901447477
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333fccfef0c83f2f3fbffcf0c43fc00c3c3c3ff00f1
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 14907847477
noncomputable def c3417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0cbffc00c3c3cf3f3c31
noncomputable def c3417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c3417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3417tl c3417tr
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3417t⟩
theorem c3417tl_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tl.values = true := by
  decide +kernel
theorem c3417tr_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tr.values = true := by
  decide +kernel
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3417tl c3417tr (by decide +kernel) c3417tl_closed c3417tr_closed
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 14911047477
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0cbcfc00c3c3c33f3c31
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfef0cfcff
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 14914247477
noncomputable def c3419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3303c4030f0f3c32
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3419t⟩
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  decide +kernel
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 14978247477
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3303c4030f0f3c32
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 15109447477
noncomputable def c3421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c3203c70f133c70fc33f3c3c00c303003f3cfc
noncomputable def c3421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfcef0cfc0e0f3bff2cfc8ff2303b3ce
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3421t⟩
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tl.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421tr.values = true := by
  decide +kernel
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 15115847477
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f1c3c7032c3f0cfc00c3c3c03f3cfc
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcc0ecfc8ff2ffcbc0e
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 15125447477
noncomputable def c3423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc320fcbc0e33f3cfc00c0c3cf0f00f1
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3423t⟩
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  decide +kernel
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 15131847477
noncomputable def c3424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30cfc3330383f2003bc0e00cbcfc03c40fc00c3c3c33f3c32
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3424t⟩
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  decide +kernel
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 15147847477
noncomputable def c3425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0fbc33f3f00f100c3c3c33f3c32
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3425t⟩
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  decide +kernel
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 15151047477
noncomputable def c3426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0fbc33f3f00f100c3c3c33f3c32
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3426t⟩
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  decide +kernel
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 15157447477
noncomputable def c3427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0fbc33f3f00f100c3c3c33f3c32
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3427t⟩
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  decide +kernel
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 15163847477
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0cbcfc00c3c3c33f3ffc
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
