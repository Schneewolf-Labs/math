import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c0M : Machine 4 := unpackMachine4 1537443217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf00c0c00c300c080030003040c03
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2817443217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c0030c0c0c3030400200c00010c04302
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4097443217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c303030c00f0c080c200c00c10008003
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 14337451237
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c30030400cd000c03030000300302
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14337451257
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0400d03070c10f070010c04fcc33303cc0007301
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c008c020c083cdcf340cd0c3730dc334002
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03fc0fc33fcc0c0c3c00cc030c0c3c3
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 14337451277
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f0000c0c0300c0c00cd00008000c000c03030003040302
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 14337451377
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30430c0330cf000c0c303cc000c
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0030f340020c08303
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14337451477
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc03020300c03030030400cd000c03030000f03002
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 14337451577
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc00c20300c03030030400cd000c03030000f00302
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 14337459217
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0c040c10034cf000c0c303cc0001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0030f340020c08303
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14340667217
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c0303000304000e
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 14343867217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f340c1003430d33c000100c0c303cc0301
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc303030c03f0c380ce0c080c20038003
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 14347067217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203343cd0008cf000c0c303cc00c1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc003003830e0338303
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 14350267217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0030c380ce0c0c30203343cd33c003030c0f30030400e
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 14356667217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c10334f3000c0c300cc0cf0
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc003003830e0338303
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 14359867217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c040c10334cf000c0c303cc0001
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c0c300fc0ce0c0800e0c38003
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 14363067217
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cd0f34cf000c0c303cc00c1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc003003830e0338303
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 14366267217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0030c380ce0c0c30203343cd33c003030c0f30030400e
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 14372667217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c0303000304003e
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14375867217
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c0c303cc0c01
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c083cd3c340cdc3373cd
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fe000c33ec30803ec0fb33e
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03fc0fc0c30c0f3033c0f0c3
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14379067217
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cf003070c13cc3f3000c0c30f0c0cf0
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f023f34c0233343cdcf37c02
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3e03fb0fe30f833ef30803ec0fb33e
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc3f0cff33f030c03f300c303cc0f03f
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 14382267217
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c133c3cf00304f3000c0c30f0c3f30
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0c0b3023c0b3cdc334ccd0f34fcd
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0f0fe0cfb33e03f8003
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f30fc33fccfc03f030f0c3330f03f
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 14391867217
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c0303000304003e
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 14395067217
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc003e0300c0303003340302000c030300030400c2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 14398267217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c0303000304003e
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 14337475217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c03030030c00cd000c03030003040302
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 14337491217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x441837bf0b51063defc2d4418000f0b60c5bdef7e00000000c805106006fc2d831601bdf800883df89b08316000df8008800789b0000000006020c58000180022037e26c20c58def7e0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x220fc4d94c004627485b4418f7e173d10600785cf441837e173c0880f136530220000d84c0004e964034418000163c0006274b220010fc4e90400000643020000321900c004006481b
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089550913) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7bf037e003c62747e263c4def78def00de01900018000), (unpackWindows 4 3 5 0x22088300040000), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089550913) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 14337499217
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11060078939b41801e24e51680078931022001e24c41680078931b5a001e24c51060003c2db418000f0b58e58000180000000006020c580001800000000c8060c70003c2d
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x321900d106000058f05ac3c4a90916b0f12a42b5ac3c4a9080040f12a42002c3c4a9091680f12a3202203c4a8c81680f12a32b5a03c4a8c808b0f12a42
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45a001e192ed68007864b45ad8952d0ed6b6254b4305a001e192c00b6254b43022d8952d0c0006254b230220000d84c004006481b00118952d0c16b6254b43
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5ad8952d6ed060003763022d8952d6c16b6254b5b45ad8952d6c0006254b5b00118952d6d16b0f12853022c3c4a14c16b0f12853b5ac3c4a14c00b6254b5b
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2968594515) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252441912719) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2401900018000), (unpackWindows 14 3 5 0x2d6b22d605ac045800b5ad045a00b40088418eb41888300040000), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2968594515) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252441912719) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 14337507217
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c03030030c00cd000c03030003040302
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 14337515217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c03030030c00cd000c03030003040302
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 14337531277
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c080003300080302c0c0b00c1003f4300c000c030300030700fd
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c003fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 14337531477
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f7f03c0030400fdfc0c0303c000c030303c0c0f03c
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc003f0c0fcf03f0300c03033c00bf00200c0800c3
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 14343939217
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330133c3001f004f3000c0c30f0c3f30
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d03070c1f307c3d
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3c0bf02303bc02f3f43fd3008302
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fc0c3fc380030c0c03f
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 14347139217
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f307c01fc040c13cc3f3000c0c30f0c0cf0
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c0bcfd0ff73fd03f70fdf0f4f3dfcf4cfd
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00ff0e000f003303bc0e3c0bf02c308f0e
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff03f30ffc3f030f0c3cc0cf03fc0c03f
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 14350339217
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307c01fc040c13cc3f3000c0c30f0c0cf0
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdfcf40fd30f7c3d3cf70fd
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ff0e000f003303bc0ecc08f02fc08f0e
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc0fcc3ff0ff0c30c0f303030c03f
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 14359939217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3df307f01030403df0040013004f3000c0c3033c0f01
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000cf0efc38303303830200383fd03f4cfd000bc0e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 14363139217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d03f7c3df304c3d3cf7c01fc04f3000c0c3033c00c1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc303fc38003030cc0ef0383020ff40020038f0e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 14366339217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3cf7f3d30f40c1f307c3df007f3033c3c3000c0c303cc3f01
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc33f00fc303030cc3ffc3bc0e3c38302f3f43fd3038003
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 14372739217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3df307f010304c3df3c3f3033c3c3000c0c303cc3c01
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000cf3efcf830330fbffd0c083fd33f7cfd3ff7c3e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 14375939217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df304c3df0f7c01fc04f3000c0c3033c00c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f000c303030fc3e3cf830233f43fd30fbf3e
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 14379139217
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0133c3cf0f004f3000c0c30f0c3f30
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4f3df304c3df0f7f3d
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbf02fff7c020c0bcc2
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0c0c0c300ffc3f
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 14382339217
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1f307c01fc040c13cc3f3000c0c30f0c0cf0
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcfd0ff73fd03f70fdf0f4f3dfcf4cfd
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030c0c003c00cc03f0f8f3e3c0bf0230fbf3e
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc3ff0fc33ff30c03ffc0c0c3c30f03f
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 14391939217
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d03f7c3df304c3d3cf7c01fc04f3000c0c3033c00c1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f000c303030fc3e3cf8302f3f43fd30fbf3e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 14343947217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0b3fd300b0fdccf40fd0ff70c1cc040c133c003030c0f30c00703d
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f030c303cc0c03fc00ccce000cc0e3c08cc23c38c03
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14347147217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30b3023c0b002cff40020c0b0fdc3040fd33c003030c0f3003043fd
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03fc0fc0c3cc0cf03c30cc03000f0033c3b00e303b30e3338303
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14350347217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0b3fdc3f43fd0c080c1c304f3000c0c3033c00fd
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f030f0c3c0fcc030c0c0033c38ccec00f303
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14359947217
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833d03f43fd33c00c100c0c303cc003d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc303030c03f3c38cce3c08cc23038003
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14363147217
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f43fd0008cf000c0c303cc00c1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c0c300fccce303830e3c38003
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14366347217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0033c38cce0c0c30203f43fd33c003030c0f300304c0e
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14372747217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400fd0c3f7f030000c030303c0c000c1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03030030ff03e00c08303e3c0f80c03
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14375947217
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0133c3cf0f004f3000c0c30f0c3f30
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fdf307c3dfcf4cfd
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3e0c0bf02f30bc3e
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0c0c0c300ffc3f
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14379147217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0bffdf0083fd33f7cfd3ff40c133c3cf03cc003030c3c30fcc00fd
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f030c03ff0fc00333fbcfe3cfbcc230fbc3efcf8303
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 14382347217
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7cf003070c13cc3f3000c0c30f0c0cf0
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3023c0bf023ff7ffdf3f43fdcff4302
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cc03f00c303f3f80033cfbf3e33fb003
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cff33f00ff03f030f0c3f30cc3f
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14391947217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0033cf8cfe0c0c30203f43fd33c003030c0f300304c3e
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 14337555217
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400fd0c3f7f030000c030303c0c000c1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fc00c300c080c0300c0c003f
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14337571237
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a5250d3399406949534ce6500d58a0d34d3383562934d34ce1a5250033994050d5800002830d58a0000d3380000000000c00d58a000003006943400000c00d58a0034d338
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x143560034ce2950d5834d338a5a50d4ce6568c000000003100543560000ce2950d5934ce2991a50d0000d68c00868e6637541435600338a6450d5834ce2991a50d0ce6568c
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2310696131920) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a50d4d33905a000003106200c00008dd7a0226943400ce4169a50d0d33905a21a5033998e5486944ce6639521a5000038cd400080e375e690002198dd79a4000000310602
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x22375e6a0c86943998cd770086838dd51ec021a6637547b21a50339094dc86944ce4253721a500000343c021a0000d4130002000c4686c86940038cd77
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1978140675) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355512918265385) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x3998c00e38dd7998dd0e37533990ce6534d30d34c00d34d33834ce0033800c40000c0000), (unpackWindows 6 3 6 0x869435621a51a50d000200000), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2310696131920) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1978140675) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355512918265385) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 14337571257
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f073013f330010304f0c3fc0c0c33c003030c0f300fc0ccc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3c30c0c0c300fcf0230083020ff733d03f70fdcff4003
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14337571297
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24e5800386c5c16000e1b1705807b6c09397b6edb01705edbb6c0022401eeae00896dbbab8000000006024e580001805c1600006024e5807b6c0
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82e03db76b60b80003dad449c3db76b5cb80f6ddad0000000c8051270003dad5c163db61b24e5b76d86c5c16ddb61b1cb80003dad
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535523276908) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb8000058f82e0000163c0000c8640300015b6100d127000058f0010ddd6d24000006430272e0ddb76b60b8376ddad00103dd6d240006eb6c22
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11bada58d1276dbb5d702243dd5d6c089377575b72e1b6ed6de0b86dbb5b70010019246dcb8007b5b782e001ed6dd127007b5d7
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36775671571) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178758208941) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36dd807bdd6cddd47bab76d1eda01900018000), (unpackWindows 8 3 5 0x22505c1cb8224e5c17272c0040000), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535523276908) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36775671571) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178758208941) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14337571437
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3f3c30f3c3c3cf0cfc
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd03043c103f7cfd
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c3000c303030c03f
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14337571457
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11680003fb5835e0002b540000003201836600016360d78000aad022c01ff302d06800b7cc00000000602d068000180b41a0055ef2d0680039fc
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11fceadcc0040064b1b45a001fdb9c08b0ff986b00019d7100d168000068f00000190c080007f3ae220000321900c08b0003813
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090493785) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3fff3a1ff201900018000), (unpackWindows 5 3 5 0x11645a168340040000), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090493785) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14337571497
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x643020001fceb88a0d98003fb50000000c8051680003fb500103fe756408b007fcc0b41a01fdf31b36800018000000000602d0680001806bea0001632d0680039fc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x47f3ab73835e000ebfd168007f6e7022c000e04c0040064b1b022c3fe61ac000675c40345a00001a3df5580004035a10000100eab400004030000321900e0d9800068f
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1134945108995) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3fff3a1ff201900018000), (unpackWindows 12 3 5 0x22cd7d60d9a2d0835f6835f55d5685a1084200040000), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1134945108995) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14337579257
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00803c1003f4c001000c030300c03000c1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc03c3000fc0f0303c080c0300c0c00c3
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 14337579277
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd0fb6c524210000100c000006430206a801f6d06135000030200103edb1491480003eb5d520000fad6909800050c0000000060290680001800000000c80408a007db41
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d8d6bd520000e7dc1aa007d85b0001db6348e909800672b00343eda98c08a000381384dc000286c0000c864037510000100e6ea000040345200001a3c0040064a1b
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2784212550659) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7d1f6c01900018000), (unpackWindows 13 3 5 0x1a06a9375008a5213d5208a421373a88a21084200040000), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2784212550659) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14337579297
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x303dd2d290840000403062401ee8e4000006430200103dd2d291270003db5c49c000f6d64e8800050c000000006024e680001800000000c804089007ba39
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6e96c63c49c000e3bc0006e96c23062401edd4c00c0f7495b449c0001a3c08900037138a90000100dd1500004030000321900c004006491b
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409823015939) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7b1ee801900018000), (unpackWindows 12 3 5 0x300c4808949d1c49c8939d154548521084200040000), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409823015939) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14337579437
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c30f3c3c3cf0cfc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c64tll c64tlr
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3c30c0c0c300fc3023ff7ffdf3f43c103f4cfd0ff4003
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14337579497
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x303dd2d290840000403062401ee8e4000006430200103dd2d291270003db5c49c000f6d64e8800058c000000006024e680001800000000c804089007ba39
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6e96c63c49c000e3bc0006e96c23062401edd4c00c0f7495b449c0001a3c08900037138ad0000100dd1580004030000321900c004006491b
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1547261969411) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7b1ee801900018000), (unpackWindows 12 3 5 0x300c4808949d1c49c8939d15c5685a1084200040000), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1547261969411) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14337587257
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f703dccf70c1c00730103073c1
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c66tll c66tlr
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3c30c0c0c300fcfc233083c20c083fdcff4c023c08003
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14337587277
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x302003f700fd3000800c1000c030300c03300c1
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f00033000cc3c230c0803c2c0f080003
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0330c0c0f03c3c0c0303c300ccc030f00f0303
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc003f003ff03c30030f00c300f0cc3c3
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14337587297
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20c0b3023c083fdc3040fdc3f73fd
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3cc0cf03030cc033f08003c00c303
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33fcf0c03fc0ff33f
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 14337587497
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30302003f700fd00c0800c1000c030300c0f300c1
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc0033c00c000300f0b03c2f0f0b0003
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0c0f03c3c0f0303f300cfc0300c0fc303
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc003f003ff03c30030f00c300f0fc3c3
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65283) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xf0fcc00), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65283) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14337595277
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003c000cc00330c080302c0c080003c03f700c1003f4300c000c0303000304c002
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ff30f0c03c3c0f0c003f0030f030330c0c3c03c300ccc0300c0f00c3
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 15620643217
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c03030030c0302000c0300100304000e
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15623843217
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc003003830e0c0c0020304cc10c040300004c013c04302
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15627043217
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000c00e0c383030c08cc10008f0100c0c0103040c2
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 15630243217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10c08f0100c0c01030400e
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 15636643217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10c08f0100c0c01030400e
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 15639843217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000c00e0c3830300080c13304c0100c00013c04302
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 15643043217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c0c30e000c0c30c08cc10008f0100c0c01030400e
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 15646243217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10c08f0100c0c01030400e
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 15652667217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc003e0300c03030030400cd000c030300c0040302
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 15652691217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x112701ada759396d6b6145127000da759396003614400000032010010da5f1264e581ad85193bad6b5b024ee800d6c093ba06b5b0008901b4bb8000000006024ee80006900224d6d2ee24e58000201
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x224da5dd8c00452f896b449c06d177c08900037130010019246d12735b45df00017c6900d12735b0eae0000321900d1270004eae00000190c0800052f8d22449c06c3ab9127000058f
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178756373109) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x297c36976b6806d1ad681ad001a01900018000), (unpackWindows 4 3 5 0x22489380040000), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178756373109) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 15652747217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0030400fd0c3f7f030000c030303c0c03001
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c03030030cf03e00c08003e0c0fbf03e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15655843217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030cf8003030ccc10c08f0100c0c01030403e
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 15659043217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc00300f833e0c0cf02300830203040303004f013304cc2
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15662243217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccf803ecc08f02c0fb0c13304f0100c0c010304302
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0fcf03030c303c00cc03cc0f0c3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 15668651217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x939606c29d64e5b5ad851939600129d64e5800d85100104edf12400443b7c49939606b61464e5800020172e806b5b01cba35ad6c00224d876ee0000000018072e80001a40089009dbb872e80035b000000003201
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x476f896b02244eddd8c08943b7763449c027577c08900037130010019246d127361d5df00017c6900d12735b0eae0000321900d1270004eae00000190c0800076f8d22449c06c3ab9127000058f
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535563397749) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1b0e809dedf10edc9dbb5b00360d6b40d6800d00c800100018000), (unpackWindows 5 3 5 0x112449d272c0040000), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535563397749) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 15668659217
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04001c0070f000c00f033c0c01
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdcc34f0d033700d3034fc10f073c1003430d
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33e3c0803ec0f8c020c08002cf34fcdc00b302
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03fc0fc33fcc0c0c3c00cc030c0c3c3
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 15668667217
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f023f370020c08ccd0f34c0dcf04fc13c373cd
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecf0803e0cfb0fe
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03fc0fc33fc30c3c3cc0cf03030f3c3
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 15668675217
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcd0c0b30233343cd3f04c0d3c373cd
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c303cc0c0c3000f003c0f833eccf8c03
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33fcf0c03fc0ff33f
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15668755217
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x108400004036210000100c0000064302000199d2c890e60004cae0000000c8040041333a390000000060008700999b073160000805cc580048e5
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1199d1d6c004006471b4398026573c08713336534398000163d8b880006135c58000100c0000c8640300013a5900c0870003613
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2389075559427) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x26733a133300c800100018000), (unpackWindows 10 3 5 0x18b8810e5c588731cc5c588621084200040000), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2389075559427) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15671843217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030cf8003030ccc10c08f0100c0c01030403e
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 15675043217
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c0c33e000c0c30308cc10c08f0100c0c01030403e
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 15678243217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030cf8003030ccc10c08f0100c0c01030403e
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 16897443217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0030c0c0c30c08f0200c00c13008cc2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 718251277
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00c3000cc0030430f0000c030300ccc0000c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0033030cc00c200f34000200c08000e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 743851277
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040cc3004f0133c000c00c0c303cc030c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f833e00cc30203343cd00080c2
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 750251277
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0030c00c0c3c330f0000303330cccc33030000c030303c0c0f330
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0333400cdc0334c0cdc033000c1c0c30c30c0033300c1
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30b00c200c0b030230c08c3cd0000803cd333343ccdc0f370002
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033330ccccc330f0cc03330c0cc0c33000cf0033300cf0c33
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 705451297
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033700c100334c30c00c33030c00307000c3ccc0000c0ccc000300c0c33030cccc0300c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f30f0cc00f3c30ccc033030cccc3330c080302c0c08cccd033370ccd0f3340033
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 708651457
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010fc003c0cf0f3000c0c300cc00f0
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0800e0c38fc10304cc10f040cd
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 711851457
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001300403c00c0c303cc033c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e0c380020304cc10334302
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 715051457
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc030e030cc03020333403cd0030830c1003f000c10c3c00030300c0333000cf0300d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 718251457
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003cc00f0303c0ccc33330000c03030cc0c0f330
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033730c10033700cd0030700c130cf030013c00430c1
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc38000ec0038300e00c0b0302c3334cccd0f334c302
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3330cc3c33003cc0c3330c380033300cf0c33
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 724651457
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330c08cc1033400e3c0433c3004f3000c0c3000f00c1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
