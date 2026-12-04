import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c0M : Machine 4 := unpackMachine4 64643257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c302000c0c100c000c0004002
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 64643277
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800303040300030002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 64643297
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c303040300030302
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 64659437
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0cd000830200040c100c0c3000f000d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 71067437
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0800e00040c100c0c3000f00cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 74267437
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800303040cd00c0c3000f0002
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 77467437
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000c0c100c0c3000f00cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 87067437
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0800e00040c100c0c3000f00cd
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 93467437
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000c0c100c0c3000f00cd
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 103067437
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3033430200f8c0100c0c3000f00c1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 106267437
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc0803ec3370c1033403c00c0c300304c02
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 109467437
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c133040cd00f303c00c303030c00c1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c30c33ecc08f0200fb33e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1344675437
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c302030c0c100c0c3000f00cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 2624675437
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0020c0800300040c100c0c3000f00cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 3904675437
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c302000c0c303040cd00c0c3000f0002
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 5184675437
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c08003030c0c100c0c3000f00cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 7744675437
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c302030c0c100c0c3000f00cd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9024675437
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0020c0800300040c100c0c3000f00cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10304675437
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c302000c0c303040cd00c0c3000f0002
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 11584675437
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c08003030c0c100c0c3000f00cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 16704675437
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c33c08302cc0b003c3370c1033403c00c0c300304c02
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 20544675437
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cf00fc00f000c0c30f0c0cf0
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc00f0c3cf0f0cfc
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccd03043c10337ccd
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f030c3c300fc0ff
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 21824675437
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc302030c0c100c0c3000f00cd
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 64691437
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf033c3cf0c3cffc003cf0f3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c080c33f37ccd0f37fcd0337ffc03043fc33f3cfc3ff0ccd
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 64699437
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d0f0400d00043010304c0d
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c3ff34002f3343cd3f34302
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 64707437
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3033430200f003030c00c1
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1344715437
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304303c003f000f0000c030303c0c0003c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00c300f0c0f020033430cd00c080303
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 2624715437
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304303c003f000f0000c030303c0c0003c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00c300f0c0f020033430cd00c080303
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 3904715437
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400fc0030403c1003c0003c000c030303c0c0303c
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00c300f0c000f00308000300008030203c080303
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 5184715437
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304303c003f000f0000c030303c0c0003c
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00c300f0c0f020033430cd00c080303
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 7744715437
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3cf3f3c03f3c3cffc003c30f033c
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf3340c10ff0ffcfff03c1
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c0c3ff343020c0c3c3
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 9024715437
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff34ccdf3343cd3037c0d03043c100340cd
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f030c3c30c080030c0c00f
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 10304715437
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10c0f000fc0030400f0000c030303c0c0003c
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00c300f0c0f020c3340c0200c080303
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 11584715437
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf0f033cffc003c30f0f3c
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcd0f040cd3ff3ffc0304ccd
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0f0c00f000c303030cc0f
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 14144715437
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0cfcf3f3c3c00f0c3c03f0ff0f3c03f003c003030c3c3033c3ff0
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfc0c30c083030f0cfcdf3343cd0337ffc03043c13337fcd
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 16704715437
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f000c1c00f0303c003f000f0c03c03030000c300303c0c0003c
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x302c0c0830cdcc337300230f0400cd3030403c1c0f0700cd
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00300c0f3f020c30b30c2c3c08cf020cc0b330203c083f02
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033f30cfcc3c3300fc033f3030c03c330c0c00c3c030f03c3
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 20544715437
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3cf3f3c03f3c3cffc003c30f033c
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf3340c10ff0ffcfff03c1
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c3ff343020c0c3c3
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 21824715437
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3cf3f3c03f3c3cffc003c30f033c
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf3340c10ff0ffcfff03c1
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c3ff343020c0c3c3
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 23104715437
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10c0f000fc0030400f0000c030303c0c0003c
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc00c300f0c0cc20c334030203c080303
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 24384715437
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343023337ccd03043c103343cd
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 74339437
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c130f7c0100c0c3000f00c1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf02c008302cc08c0e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 106339437
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3000f00c1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3f0fb003030ff020c0b3023c08c3e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 71147437
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cf020c0b302303b0fdc3040fdc00403030c003c0304c02
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 74347437
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3000c0c33c08302cc08c0ec3f70c103f403c00c0c300307002
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 77547437
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3303b3023c0b003c3f70c103f403c00c0c300304302
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 87147437
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3000f30c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cf023008302cc08c0e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 103147437
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303f430230fbc0100c0c3000f00c1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 106347437
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030ff02cc08f0230fbc0203f70fd030403030c003cc304302
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 109547437
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43023307cc103f703c0304c3000c303000f30c1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00c0c3c30f33e3cf8c3e3c0bf020cfbf3e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2624755437
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0c3c30cf020c0b302c00f0fdc3040fdc00403030c003c0304c02
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3904755437
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f030f0c33c08302cc08003c3f70c103f403c00c0c300307002
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 5184755437
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30cc0fc00f3023c080c3c3f70c103f403c00c0c300304302
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 11584755437
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003030c00f03040fd00c0c3000f0302
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 16704755437
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0c3c30ff02cc08f02c00fc0203f70fd030403030c003cc304302
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 64771437
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcfd0c080c30f040fd3ff3ffc0304cfd
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 64779437
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cffdfff430233f7cfd03043c103f43fd
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1344787437
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c2030c0c100c0c3000f00fd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 2624787437
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f0f08302030800303f40c100f403c00c0c300004002
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 5184787437
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2000c0c303040fd00c0c3000f0302
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 7744787437
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf000c10ffc0003c00cf030f00f3c00330000c0303003cc033f0
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0330c00cf0333c03c203f080ffd003f403fd00c0800c3
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 10304787437
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c2030c0c100c0c3000f00fd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 23104787437
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c083c2030c0c100c0c3000f00fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 5184795437
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c30c080030f0c0fd03f00c100f003030c3c3030f0cfd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 7744795437
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7ffcf3f03fc3ff00c1
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c0c33ff7ffd0c083c3
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 9024795437
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3cf7f3d03043c10cf40fd
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf030c3c30c080030c0c0cf
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 10304795437
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c03cf03c0830fd00c0800c300304303c003f0f030000c03030000f000fd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 11584795437
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0cffdfff430233f7cfd03043c103f43fd
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 20544795437
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0c30f0c3ff33f7cfd03043c103f4302
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21824795437
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff030c3c30ffcffdfff7cfd03f4cfd0ff4302
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 23104795437
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c03ff03f0830fd00c0800c300304303c003f0f030000c03030000f000fd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 67843457
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800e300403000f00c1
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 71043457
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800330040c100c003c0004002
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 74243457
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000c0c100c003c3004002
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 77443457
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c00e000c0c100c003c3004302
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 83843457
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0800e300403000f00c1
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 87043457
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800330040c100c003c0004002
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 90243457
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0800e000c0c100c003c3004002
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 93443457
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c00e000c0c100c003c3004302
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 99867457
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3033430200f8c0100c0c3000f00c1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 99947457
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80c300fbcfd0c08c3e03f4c010307c3000c0c3000f0cfd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 103043457
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e300403000f00c1
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 106243457
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c0f8f0200fb0030c0b0c13008c0100c003c0307302
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 109443457
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203070c1330703c00c303000f0c01
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c30c33e3c0803ec0fb33e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 115867457
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e1c000f884d058004c350000000c804d058000201b416000080400011bba1901a002357b0003008ddc05e2c0237700068000058c000000006030e40000180c5a00001631728008d5ec
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82e446ee14d78b0003873000c000e04e505b7749625e1c000100c00311bb85382f001f2ce806800046aec5a00011ab8000377430282f046ee964000006430282f00001c48d05b774962
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544097053749) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11bb011a00100018000), (unpackWindows 11 3 5 0x105e178b4172c5a0b9400682f0e9416682c0030000), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544097053749) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 115875457
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf30f3c333c0003cc00f0c0f0033c000f0000c30030c03c30cf0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c10cf04c0c100f0703c10c00400c1c03f00cfcc33f300c1
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00fb0f0233c083f0230c0833020fc340302c0c080f02
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0f0cc33330c03c3c030cc0c3c3cf8c0030030c0cc3
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 119043457
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e300403000f00c1
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1402243457
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e030c0c100c003c3004302
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2682243457
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f030803e000c0c1000800100c003c3004302
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 3962243457
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c200f8003030400200c003c3004302
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 5242243457
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3030430200c003c30040c2
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 7802243457
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e030c0c100c003c3004302
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 9082243457
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f030803e000c0c1000800100c003c3004302
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 10362243457
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c200f8003030400200c003c3004302
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 11642243457
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c0c3030430200c003c30040c2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 15482243457
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 16762243457
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc080c100c003c30070c1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f030f0c300ff03ec308cc200fb003
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 18042243457
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc20030b30c100c0830c2003043001cc004003c000c0c030300f030c1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc30c3cc30cc03fcc00cc33e0c00cc03ecf308003e00cf800c3
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 21882243457
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 23162243457
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 24442243457
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c003c3004302
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 125443457
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c0803e300403000f00c1
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 64643477
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f3023c0b003c304c0200c003c0304302
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2627843497
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0b03c10c00830c1c0304c0c100f04c001c00f000fc003c00030c00c0c030000f000c1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f00f0f03c3c030c30030030cc0c3c0c38cf0200c380f0230c083302c3c08c003
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 15427843497
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc304f00100304003c000c0c030003c000fc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00c300f0c030e00c080f020c0383003
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 71043497
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0830e300c0c100c303000f0cc1
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 2634243497
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c00f000c0c20c38c0300080c1330403c00c30300004302
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 7754243497
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c20c38c030304cc100c303000f0302
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 9034243497
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c00f000c0c20c38c0300080c1330403c00c30300004302
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 15434243497
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300c0c30c380c2003800300080c1330403c00c30303004302
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 20554243497
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10c083fc0304cc10fc003c00c303003c00fc
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff030c3c30f0830e300c03f
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 21834243497
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20c38c030304cc100c303000f0302
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 77443497
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0830e300c0c100c303000f0cc1
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 83843497
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1865e464d058003c2182e8f7bdf820ba006f7e082e837bdf80000000320101a0fc317700033f0cbc001a03c31770068000058c000000006020b40000180000c3c32f020ba00037e0
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd05bdf8a33000d865e12cd058078a333416000100c0030003813341637e28cc068007862e01a037e18b80000064302341637bf144d05bdefc510000cbc8c080683df862e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894830050385) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7e06fc0078c32ef7bc6f7806f7e183c300018000), (unpackWindows 4 3 5 0x1a0682c0030000), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894830050385) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 87043497
noncomputable def c113tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x41d49d26c1cb751949b0041d46526c1cb752749b072dc0001631cb700749b000000000601cb40000180019c000163010700749b0
noncomputable def c113tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20e58003a210000000c804ce58003a215b96000e885cb752745cc041c01d1731cb751945cc041d465173010752745cc
noncomputable def c113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973269513676) c113tlll c113tllr
noncomputable def c113tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd3a328e56e5b28ca398396ca328e4008328ca3900203a328e4003328ca3933963a328e56e58e8ca3983963a328e4ce5b28ca39
noncomputable def c113tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e5b293a3983963a4e8e40080e93a393396ca4e8e4ce58e93a395b973a328e60e5ce8ca3900213a328e56e58e93a39
noncomputable def c113tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886322022969) c113tlrl c113tlrr
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820562489) c113tll c113tlr
noncomputable def c113trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x41c01d18b8000519481a019c01d18b9cb7007462e83973a4e8e40084e93a390020ca4e8e4ce5ce93a395b973a4e8e40000064302
noncomputable def c113trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e580004030001465210800052748423396000100dcb7527462e72dd46518b8107519462e019d49d18b8107527462e
noncomputable def c113trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27734394414) c113trll c113trlr
noncomputable def c113trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83973a31d4e0e5b28c7530020ca31d4d6e5ce8c75383963a31d4c0080e8c7535b96000dd4e0e580037535b963a31d4d6e5b28c753
noncomputable def c113trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x84e937530020ca4dd4d6e5ce9375383973a4dd4d6e5b2937535b963a4dd4e0e58e9375300203a4dd4e0e5b293753
noncomputable def c113trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2229847891) c113trrl c113trrr
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320467) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2260682226233) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x149d28ca00749d26ca4c749ce8c65183a300018000), (unpackWindows 9 3 5 0x10041ce5b806741cb5b96672c0030000), c113t⟩
theorem c113tlll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlll.values = true := by
  decide +kernel
theorem c113tllr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tllr.values = true := by
  decide +kernel
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973269513676) c113tlll c113tllr (by decide +kernel) c113tlll_closed c113tllr_closed
theorem c113tlrl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlrl.values = true := by
  decide +kernel
theorem c113tlrr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlrr.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886322022969) c113tlrl c113tlrr (by decide +kernel) c113tlrl_closed c113tlrr_closed
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820562489) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trll.values = true := by
  decide +kernel
theorem c113trlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trlr.values = true := by
  decide +kernel
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27734394414) c113trll c113trlr (by decide +kernel) c113trll_closed c113trlr_closed
theorem c113trrl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trrl.values = true := by
  decide +kernel
theorem c113trrr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trrr.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2229847891) c113trrl c113trrr (by decide +kernel) c113trrl_closed c113trrr_closed
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320467) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2260682226233) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 2650243497
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1c00f000fc3000400f0000c30030300c0003c
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330080c02c300b03c13030430c100f043002
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00333c08030ec0c380f02c0c08c3020cc0b0f02
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c03c3c0f0f00c300c0f03030030cc0c3
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 15450243497
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x20300800c10c30403c1000f000fc000c0c030003c0f001
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc03030030c03c300c38000303c08000e0c0383003
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 93443497
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3073cc1cc30400c10c3040cc100cf0003c300f00330000c0c03030cc0c33c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c30030c30c30330c0c030f00c300300c38c30ecc00f3c03
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 99859497
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c003300c3020f340020cf800d0304cc100f0030c0c0cf000040cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 99867497
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34cc1f3073cd030403c30f0cf000c3030f3c30c1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30cc0303fb0fef00f33e3cfbf02cc08f020cfbf3e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 99939497
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd0304cc1f307cf000f3c3000c303033c3c01
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c33e3cfbf3e0c08c3e0ff4ffdfff7c3e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 99947497
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c13307cc1f3c003c00c303033c3c3c
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcfe300fc033cfbf3efff43020cf8cfe
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 103043497
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c0833e300c0c100c303000f0cc1
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 2666243497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08cc1000b00200040c100c303000f30c1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f300c0c3c30f33e3c08cc20cf8003
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 9066243497
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08cc1300830230040c100c303000f30c1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03030f0c30cfb33e330803ec0fb003
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 15466243497
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08cc1300830230040c100c303000f30c1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc03030f0c30cfb33e330803ec0fb003
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 21866243497
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c0fccc20cf8c030304cc100c303000f0302
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 109443497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f33e3c0833e300c302c304cc1c0f0030c0c003c0307302
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1395843497
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd058003c21000186de46400069b791982e8f7bdfa20ba006f7e882e837bdfa0000000320101a0fd357700033f4dbc001a03c35770068000058c000000006020b40000180000c3c36f020ba00037e0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd86de12c00369b784b341637ea8dc0030003813341601e28dcd05bdfaa3701a0f7e9ab806800786ae01a037e9ab80000064302341637bf544d05bdefd510000dbc8c08d058000403
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894830050641) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7bf437e803c69b7c36ef7bc6f7806f7e9a3c340018000), (unpackWindows 4 3 5 0x1a0682c0030000), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894830050641) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2675843497
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17a85e4d5dc01a03c357700030f0dbc082f43c36f000685e4d5dc5ea000016300035e4dbc0000000006020b4000018001a000016320bd5e4dbc0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3505c9b7969341786de5a60ba61b774982e8000dd84d05c9b79693416000f0875058003c210000000c80400049b7919000186de4660ba49b7749
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625660904924) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3505b6eed523416000100cd05806ed52d41601bb548d05b6eed525ea0dbc9ab806800786ae00000190c0800036f230201a0dbc9ab97a800786ae
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd86de12e0bd49b783b82f586de0ec00349b784b341601e28df5058078a37000c000e04cd05b6f2a37d416dbca8de0bd000383b
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643608663043) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643711125865) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf186de4dbb6f21e1b79340018000), (unpackWindows 7 3 5 0x105e97a800d0d416682c0030000), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625660904924) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643608663043) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643711125865) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 3955843497
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x48b89d50f7521a4227543dd4800019d50f752103167543dd482da59d50f7520c59200000b0c2da41d51984c122c8000003000000000000c00c188000003000064800002c30b6900de66130
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2e248378f2dd108920de3cb7442249d50f2dd001920de3cb7469648378f2dd001927543cb7469649d50f2dd122e20de3dd4840c58378f7520b6960de3dd4869088378f7520b8927543cb74
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26002840904) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6903143dd516522da50f754598922c0003788522da5198544148b69e661510503060000de211922c00037884000050f754192e24837992e1000000000c40100001e3dd5065648b0000de21
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a40c000006020000000c41809648b78f754898922de3dd5224b69078f754898922d43dd5224b69050f7548948b69e3dd5164648b50f754895922d43dd5224648b78f75489
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461848452748377) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 202939172277124) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4224800de3cb8b6903dd522323164800de3cb9a59200378f2e2e24800de3cb8b8923dd50f2e42248f7543cb8c5923dd50f2e6903000de586801923dd50f2e69648f7543cb8019200378f2e
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x48b68000341e90306000008031922d985489a9648b6615226a8922d985489a8648b3dd5226a5922cf75489a922da50f750526903000de64f922da3dd5164248b69e3dd414a248b3dd5226a
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461847460649278) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2da5943dd494d22e250f752535922c00de68fe248b00379a3f0001943dd494d648b3dd51a3f8922cf75468fc00060000d2135922c0000200cb69000000c0f1922cf75468fc648b00379a3f
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xb6900de3cc7740c58000349ee248b3dd51a678922c00de699cb6907543cc7769089e3dd494d22e25198525300019e3dd494cb69678f7525348b89e3dd494d22e279985253
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461942270939731) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110548163233795) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1037370882) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x79985466100379e3dd50f74379975464f7540de3dd50f0000c0000), (unpackWindows 18 3 6 0x6908922e248b68b69640c5908922e249a5923164801922da41a40c8922d648b1922d0306000180000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26002840904) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461848452748377) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 202939172277124) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461847460649278) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461942270939731) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110548163233795) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1037370882) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 5235843497
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x670ecd5d472e43b36ae0003570dab872e55c36ae1727000058c00000000601cb40000180019c00016300030ecdab8
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e5d9b5c493396000ec864e58003b21339766d712400059b5819019d5c35751727570d5d40000000c80400061b5819
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591032468948) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e58000403019cdae1ab972736b86ae3396000100c06700766ae939786d712400000643020000dac0c0972700766ae
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb961b5763000d86d5d0dcb9000375b72e566d5d8e4e5b6b8937339601da4de4e580769373396dae24dc00359b5743
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320467) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886342114377) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6d7001db0dad9b5ae1a3b340018000), (unpackWindows 7 3 5 0xe5c972700ce9396672c0030000), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591032468948) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320467) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886342114377) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
