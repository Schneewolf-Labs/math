import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def c0M : Machine 4 := unpackMachine4 714249537
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc0cd000800e00f00c100c0c3003c03c1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 21194273217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00200380ce03043c100c0c3003c00cd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1994289217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 3274289217
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c000e0000800c200c3800c1033040330000c030300000400cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 4554289217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 5834289217
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 8394289217
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 9674289217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c000e0000800c200c3800c1033040330000c030300000400cd
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 10954289217
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 12234289217
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00308000e00c380cc1003340330000c03030003040002
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14794289217
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00308000e00c380cc1003340330000c03030003040002
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 16074289217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333043cc1c03040cc1c3304c3300c0040330000c03030c0cc000c1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cc003fc0c38c30e000cf00c200038c002c0334000200308030e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 17354289217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x830020333400cd30334cccd003043330cccc33030000c0303000cc00cc1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc0033300ccc03f000383cc2cf30b30c20030830c203308030e
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 21194289217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00338003300038000200308030e00f0400c1033040330000c03030003c000cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 22474289217
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00308000e00c380cc1003340330000c03030003040002
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 23754289217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00308000e00c380cc1003340330000c03030003040002
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1994297217
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 3274297217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 4554297217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 5834297217
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 8394297217
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 9674297217
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 10954297217
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 12234297217
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 14794297217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 16074297217
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e00cc0c2c334002c00b0c2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 17354297217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c20008c02030800e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 21194297217
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00080c203380c10f040f000c0c300c040cd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 22474297217
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 23754297217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 714305237
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc10334c0c00c303030c00c1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c0b00e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 714305257
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302003b0cdc3040cdc00403030c0c0c0304002
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 714305277
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302003800203370cd030403030c0c0cc307002
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 714305297
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ecc08f0200cc00203370cd030403030c0c0cc304302
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 714305337
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30300c100c0c3000300cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 714305377
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302003803303040cd00c0c303030002
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 714305457
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc337c0100c0c3030f00c1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cff020c0b3023c0800e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 714305477
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd00080c100c0c3030f30c1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 714305537
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff0c3c00c0c300fc00fc
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f3803303cc00e03340020c080ce
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 714305577
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc30200380ce03040cd00c0c3030f0002
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 714329537
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce00cc00e03f400203380fc03043f000c0c3030f03c1
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 714369217
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce03043c100c0c300fc00fd
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 714377217
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33000800e03383c100c0c3003040fd
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 3274385217
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 4554385217
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0fd00c0c300304002
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 5834385217
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f03f400200c0c3003043c2
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 8394385217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf00c3803c2000380033000080cc1003f40330000c030300030400c2
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 9674385217
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc0c103f400100c0c300c04002
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 16074385217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fc3c200380ce30f40fd00c0c300304002
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 17354385217
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fc00ecf08fc2303b002c3f4002c30403030c00c103f43c2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 18634385217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0800233f7cfd0f0b0c103f7c3000c0c3003070fd
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff3ce3f3b0ce00380ce0f3bfce
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21194385217
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f3800e033803300083c103f43f000c0c3003043c2
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 22474385217
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fc3c200380ce0f040fd00c0c300304002
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 714393237
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033000800e0fcc0fd03070c1333003030c300cf3330fd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 714393257
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000800e00cfcf3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 714393277
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033003b00e0fcf0fdc3040fdf33003030c0ccc0304002
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 714393337
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc03c303f0c0c330030c0c0300c0c0f030330c
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c080002030080302033f403fd0ff3000c1003f40ffd
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3003cc0cf300fcc0333030380033030cc0f33
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 714393477
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7cfc00c0c3033f00c1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c00800ef0383f3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 714393537
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f3803300380fd00080ce03043fc3ff03f000c0c3033f03c1
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 714393577
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc00e03383ce03040fd00c0c3033f0002
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1034241217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e03383c100c00f00304002
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 15242289217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00308000e00c380cc1003340330000c03030003040002
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 15242297217
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 15242313217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0030400cd00f3433f0000c030300c3c03ff0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03ccc003f00cfc0033003080cc2000380333
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15242369217
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce030800e0f383c103f43f000c0c300304002
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15242377217
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c200380ce0f040fd00c0c300304002
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 715193237
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c30c033ccc
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000800e00cc3f3
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 715193257
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 715193277
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7ccc00c0c3033300c1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033003b00e00cc3f3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 14923193217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038002300800ec3040fd00c0c3003070fd
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3f338033c0cf3f3
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1035369297
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc0cd00c800e00300c100c0c3003c03c1
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1035369397
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc0cd00c800e00300c100c0c3003c03c1
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1035369597
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380f300c800e03380c10f043f000c0c3000f00cd
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1099369597
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200380ce03043c100c0c3000f00cd
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 6155393217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 12555393217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 20491393217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03200380ce03043c100c0c3003c00cd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 25355393217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce0f383c103343f000c0c300304032
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 25419393217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380f30f040cd00c0c300304032
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 75409297
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c130307033030cc03030000c3003000cc0300c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c38c003c0038030ec0c3800f2c03cb00cd0f30400cd000c8000e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 139409297
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330700010030700c1c0cc0c330000c0303000cc0300c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30e3000c000e00c3b030e000c800f20f30400cdc033700f2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 203409297
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc13330400c1c03040cc1c0cc0c330000c0303000cc0300c
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30e3000c000e00c3b030ec00c800f20033700cd000cb00f2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 267409297
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333043cc1c03040cc1c3304c3300c0300330000c03030c0cc000c1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300033000f030e30c380003c03c8000ec03340032003c8030e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 395409297
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc38c003000c800f20003800c1033040330000c030300c03000cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 459409297
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10cc0733010c004330cccc3330010c0303330cccc33030000c0303000cc3300c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc33000cc0c3000380cf2333c8030e003c80032300c80ccd00334c0cd33334c0f2
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 715409297
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc1cc030330cccc303330cccc33030000c0303000cc0300c
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc000e00c38c033000c800f2303340ccd333340cf2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 779409297
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c330303330cccc0c00c00cc30330000c03030cc0c0c330
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc1cc0370cc1333043cc1c030430c10c0073001003040cc1
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c80032c00c8c032033370ccd0033700cd30334cccd
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cf0033300cf033300c3b030ec33c8000e30038c30e
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 843409297
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc0c30300c0ccc33330cc0300330c0cc33030000c030303c0c0c330
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0c33400cd0f3073cc1c03340cc1c330400c10cc33330cc0304ccc1
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf2000380cf2c03c8c0f2c33c8c032cc0c8cccd033370ccd000c800f2
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf3333ccc0f3003cf00f3033cc330eccc3b030ecc038030e30c38c033
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 907409297
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033cc0ccf03300c3800f200038c0330033400c1033040330000c030300c0300032
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1099409297
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3304ccc1c030430c103304c3300c0300330000c03030c0cc000c1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c38c03330038030ec0c3800f2c03c800320033700cdc00c8000e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 1163409297
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdfc03000c103304300c000c0303000cc0f00c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc030e300cff0f2003c830f23c3c8000e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 15371409397
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff03030f0cccc0f3000c0c300cc0cf0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f040cdc3370c13004f010304cc1
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0383f2cfc800eccc80f200cb0320ccb0f2
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3cecc380cec33b3ce
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 75409497
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc1f3304f0c10030700c1033070330f0cc03030000c3c03000cc0303c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c38f003f0038030ec0c3800f2c03c800320033700cdc00c8000e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 139409497
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3307ccc10030700c103307c3300c0f00330000c03030c0cc3c001
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30e3c00c000e00c3b030ec00c800f20033700cd000cb00f2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 203409497
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c00cf3c3300ccc0f33000cc30330000c03030cc0c0c330
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc0337ccc10f304fcc1033070cc10ccf000c1c0304ccc1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf2c33cbc032003cb00f20f3340032f03340ccdc33370032
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc33f30cf0030c30cf0c3c0c38c30e3003bc00e00c3bc30e
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3c3f0cc00), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 267409497
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3304fcc1c03040cc1c3307c3300c0f00330000c03030c0cc000c1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000cf003f0c380003c000c000e00c3800f2c03340032c03cb030e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 395409497
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc38f003000c800f20003800c1033040330000c030300c0f000cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 459409497
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00c030e0c00c00f200334003200038000d003040cc1000f000300c0c003300c0f0300d
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 523409497
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd00304333ccccf00cc10c0f03330cccc33030000c0303000cc3303c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcc33c00cf0c30cc3b300e00c3b330e000380cf2333c800f2000c8c032303c8300e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 715409497
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103304333c3ccf3f33c00cc0303c000c03030fc0c3f03c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ccf033fc0ccf0f3003c8000e3c337f0cd000c8030e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 779409497
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c3f0f3fc3cfc0f0303c3c0f03c3c3ccc30330f0cc33030000c0303000cc3f330
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c037f00d3f3070cc1f3307fcc1fc30400c1c0307f33c0ccf0f33cfc0040cc1
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cb0cf2003cb0032f00cb00f2ff3343ccd3f33700cdfcc3400cdf03340032
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3fc3cc30f33c3cc3cf33ccccf033fc0cf030ef0038030ef0c3bf333
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fcc00), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 843409497
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0cf3f3300c0f3303cfc0c00330000c03030cc0c0f330
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdcf337c0cd3c337f0cd003040cc1cccf0f33cfccf000cd
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc0380cf2f33c8000efc0c800f2ff3340032f00cbc0f2
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cff0f30f3cf3cf30c3cf30f33cc3bf30e3c0ccf0f3
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 907409497
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc000e000c800f200c3800c1033040330000c030300c0f000cd
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1163409497
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333043cc1c03040cc1c3304c3300c0f00330000c03030c0cc000c1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f03300c3b030e30c3b00f20003b0032c03340032003c8c00e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 16651409597
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0ff030f0f3cccc0f3000c0c300cc0cf0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd00cb03203370cd03070c133043cd
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0e0c3b30ecfc800e03cb0f20fcb00e
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3cec338cce0f38fce
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 75417297
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3c800e00c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 139417297
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f2003803203370cd03c80c1cc04f01000403030c0c0c0c070c1
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 203417297
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3c800e00c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 267417297
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c00e000c0f2c334032c3cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 395417297
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c800e0c040c100c0c3030300cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 459417297
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f2003b03203370cd00c80f2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 715417297
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3c800e00c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 779417297
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0f2003b03203370cd00c80f2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 907417297
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c303033301
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cf0f2c33403203c800e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1099417297
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303033301
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00ec0380f203370cd00cb0f2
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1163417297
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0cccf200c80f2f3c83010304c0c00c0c30f0300cd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 75417497
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c130f030100c303030c3301
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3c800ec038032f3040cdc3340f2
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 139417497
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c0700100c0c3030f0301
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f20038032c3040cdc3340f2
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 203417497
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c3030f3301
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f2003b03203370cd00c80f2
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 267417497
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c3030f3301
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00f0f2c33403203c800e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 395417497
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03203c800e0c040c100c0c3030f00cd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 459417497
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xef00c03230340cd03c83010304c3c00c0c30000400d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 523417497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c3030f3301
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e30380f2c334032c0cb0f2
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 715417497
noncomputable def c123tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x242bc7726e2abbf1dc9b8242a01f26e2abb807c9b8baee01f26e09aa800058caaee0001632ab48000180000000006008c38000180bad20000602ebb800058c
noncomputable def c123tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x90af27c5ccaaefc9f173090af1dc5ccaaefc771732ebbf1dc5cc242a01f1732abb807c5cc242bc9f26e2abbf27c9b8baefc9f26e2ebb807c5cc
noncomputable def c123tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211546970552) c123tlll c123tllr
noncomputable def c123tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26abc771cb6abbf1dc72daaee01f1cb6ebb807c72d242bc771cb57758003e25242a01f1cb61558003e250000000c8040460003c1dd556000f8949aa807c72d
noncomputable def c123tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x483b8ec550134ee3b154002727884101203e3b15404d0f8ec55baefc9f1cb40020078d31242bc9f1cb49aaf27c72daaefc9f1cb400271d8841
noncomputable def c123tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211546969901) c123tlrl c123tlrr
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211547624908) c123tll c123tlr
noncomputable def c123trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85573e3b977555cf8ee5d8556ee3b977555bb8ee5d5dd6ee3b9761558f8ee5dd5563e3b9740483b93c5501353e3b1540480f93c5501213e4f1557758f8ee5d
noncomputable def c123trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x271d886901180000e0a155cf93e5dd5573e4f975775cf93e5d8556ee4f977555bb93e5d85563e4f9775558f93e5d5dd63e4f975775bb93e5d
noncomputable def c123trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612172553821) c123trll c123trlr
noncomputable def c123trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21558003bf35dd6000efcc0484f93ae2d556000120d775800048301213e3ab880480f93ae20134000eb880480f8eae20120ee3ab880483b93ae2
noncomputable def c123trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2155cf93bf35dd73e4efcd7758f93bf38556ee4efcd775bb93bf385573e3afcd775cf8ebf35dd63e3afce155bb8ebf35dd6ee3afce1558f93bf3
noncomputable def c123trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290710277107) c123trrl c123trrr
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872462) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19410775125) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ee007c9f26ee4c7c9cf8e771c3e380018000), (unpackWindows 12 3 5 0x13575deabb9355242a02400462eebd5570aac0020000), c123t⟩
theorem c123tlll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlll.values = true := by
  decide +kernel
theorem c123tllr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tllr.values = true := by
  decide +kernel
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211546970552) c123tlll c123tllr (by decide +kernel) c123tlll_closed c123tllr_closed
theorem c123tlrl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlrl.values = true := by
  decide +kernel
theorem c123tlrr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlrr.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211546969901) c123tlrl c123tlrr (by decide +kernel) c123tlrl_closed c123tlrr_closed
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211547624908) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trll.values = true := by
  decide +kernel
theorem c123trlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trlr.values = true := by
  decide +kernel
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612172553821) c123trll c123trlr (by decide +kernel) c123trll_closed c123trlr_closed
theorem c123trrl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trrl.values = true := by
  decide +kernel
theorem c123trrr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trrr.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290710277107) c123trrl c123trrr (by decide +kernel) c123trrl_closed c123trrr_closed
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872462) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19410775125) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 779417497
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c3030f0301
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f2003b03203370cd00c80f2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 843417497
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x242b3c7173090abb1c5cc5deaec7173090a8f1c5cc242b3c726e177acf1c9b85dea3c7173090abb1c9b8242a3c726e177a8f1c9b85dea000163000000001805a4e00006008c3800018026aa000163177abb1c9b8
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9aacf1c72d242b3c71cb577acf1c72d5deaec71cb49aa8f1c72d242aec71cb49aabb1c72d242a3c71cb6f558078e25d55601e38940460003c1d0000000c806ab48003c1d855601e389577a8f1c72d
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613514261964) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ab48000382d557c9e397400271d88698557c9e3976f55f1d8e5dd557c763976f55f278e5daaef8e4f15404d638ec5501218e4f154048638ec550009c7621040027278841aaef8e3b156155f1d8e5d
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55f278bf3bd57c762fce155f278bf3bd5601e2fcf5558000483855601e2fce155f1d8bf3aaef8e4eb8aabbe38eae201218e4eb8804d0003ae20008000183aabb8003ae201218e3ab8af558000483
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18790482818) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537365809) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x278e3b1c1e39c9e38ec0078c7278e380018000), (unpackWindows 13 3 5 0x9aaaee4d5577a921501200233555deab855755a40020000), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613514261964) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18790482818) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537365809) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 907417497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203c800e0c040c100c0c3030f00cd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1163417497
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c3030f3301
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e333b0f2c33403203c800e
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 75433217
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c03200380ce03043c100c0c3003c00cd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 139433217
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30300c800e030403030c00cd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 203433237
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c13304c0c00c303030c00c1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c00e00c80f2c3cb00e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 203433257
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3c803203c800e03340c1c304c0c00c0c30c0070cd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 203433277
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3cb03203c800ec3370c10334c0c00c0c300304032
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 203433297
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30300380f2c3cb003c3370c10334c0c00c0c300304032
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 203433457
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030f00c1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0c00ec0c80f2c3c8303
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 203433497
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3030f30c1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0303cb0f20038303
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1547433217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038303030c0cd00c0c300304032
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2827433217
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 4107433217
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038303030c0cd00c0c300304032
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 7947433217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038303030c0cd00c0c300304032
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 9227433217
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 14347433217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 15627433217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f30300383033c0c03203370cd030403030c0c01c307032
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 20747433217
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00380ce0c0c3c103340f000c0c300304032
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 22027433217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 395433217
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff00030430f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303c0c0f32000380c0e000c80c320333403cd03f340332
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 459433217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c000e00c0c033203f34003203cc800cd0300400c10cfc000300c0c030f00ffc003cd
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 779433217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33c03803200383330334cc1f3040c100c0c30c3070cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 843433237
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f307c0c00c303030c00c1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc00e00c8cf2f3cb00e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 843433257
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccc00e33cbcf20ccf0cdc3040cdc00403030c3c0c0304032
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part111

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def c150M : Machine 4 := unpackMachine4 843433277
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccc00e33cbcf20ccc03203370cd030403030c3c0cc307032
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 843433337
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ccc0cd00c8cf23033c0c00c0c3000300c1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 843433377
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c30f0330c1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc0ef3c800e3038333
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 843433457
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c30f0f00c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00ec0c8cf2f3c8333
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 843433537
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c0c300fc0cfc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300380ce0f38cf20f040cd00c8ff2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 843433577
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203370cd00c80c100c0c30f0f30c1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfcce003b00e3338333
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2187433217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c303030c30c1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333003b00e0cccf33
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3467433217
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc03203370cd030403030c3001c30400e
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 4747433217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf032c334032c30403030c00c1033400e
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 9867433217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f003833333ccc0d033400100c0c300304032
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11147433217
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec334032c0cb0c100c0c3003040cd
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33f038333cccff33
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 16267433217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c30f0070c1
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf330038333cccff33
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 23947433217
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec334032003b0c100c0c3003040cd
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f338333cccff33
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1035433237
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20f373cd00c8fc103343c1c304cc1cf070cd
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1035433257
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373c13f0400d03070c13f33001cc043c1
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3833203c83f20f373cdcc340cdc334032
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cf38033033b0ce0f3b033
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1035433277
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdcf04fc103370c13330fcc03043c1
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332cf34032c0c80f2
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38333cccf0ce0c3b30e03383ce
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1099433237
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20f373cd00c8fc103343c1c304cc1cf070cd
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1099433257
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc373c1c0370c1c0073010304cc1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380f20fc8032c3343cdcf34332
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce0c3b30e0338c33
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1099433277
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cd03070c133070cd
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3f2003b0f20ccb33203c83f2
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3cecc380cec33b3ce
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1099433297
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33700cdc3304ccc10f30700c10c304300c000c03030003040cc1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cccc33330c38c03300cccc00e00c3b00f2c00c800f20003b030e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1163433237
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13f303cccf300c1c333f0c033330cf03030c3c30ccc
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c80320ccb0f20f340cdc334fc10f073c1ff073cd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc3cecf3b33333380cec33830e003b00ecc3bcce
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1163433257
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdcf0700dcc040c1c30730d
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830e33cbcf20cc80f2c3c83f2
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf330f38c33c338ccef33bc33
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1163433277
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34032c0cb0cd03070c103343cd
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ef3c83f203cb0f233cb3f2
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc3cec338ccef33b3ce
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1163433457
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc033700c13c307f0c1cccf3f33c000c030300ccf000c1
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30333f0ccc000ef00380333f33c8fcf2c00c80cf2c33cbfcf2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1163433497
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c8ccf2f33c80cf2c03340032c33cb00c1fccf000c1cccf000300c0c0333c3ccf000cd
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cfc3333c3cf0333fcf38033330ccf33cef033833cec0038fcf2ff3c8000e30338f3ce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 6155473217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103f70c10f073c1c3c0cf000c0c3003c00c1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c033c0cf00f00380ce0ff73fd00cb0ce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 12555473217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00380ce00cc3c103f40f000c0c300304032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 20491473297
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00c800e03380c10f040f000c0c3003300fd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 24459473217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00383c330fc0fd00c0c300304032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 24523473217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0ce0f0cc3f03f403200c0c30030400e
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 25099473217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ffd00c80fd00c0c300304cfd
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 25163473217
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3f4032003b0c100c0c3003040fd
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcff3f3383f3cfcfff3
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 25355473217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3ce00380ce0fcc3c103f43f000c0c300304032
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 25419473217
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff03383ce0fcc0fd00c80c100c0c300f0400e
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 11489217
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3803200380ce03043c100c0c300fc00fd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 11497217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33803200383c100c0c3003040fd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1291505297
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 2571505297
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2003b3f200c83f23fc80fd03070c1f33003030c0ccc00070fd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 3851505297
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 7691505297
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f200380c100c0c3033300fd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 8971505297
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c307ccc00c0c303330c01
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f200cb0320fc8ff2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 10251505297
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3b00f0038c320fc80ce33f40c103f7c3000c0c303330032
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14091505297
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc800ecfc80320fc8ff203f40c1c304ccc00c0c30f3330fd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15371505297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2003b3f200cb0320fc8ff2
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 16651505297
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc0307c3000c0c3033330c1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 20491505297
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd00c800e0304ccc3f30cf000c0c303fc00fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21771505297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307ccc00c0c3033300c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc00ec038ff200c83f2cfcbff2
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1291505497
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304cfc00c303030c3cfc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc800ec03b3f2c3f40320fc8ff2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 2571505497
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f200c83f23fc80fd03070c1f3f003030c0cfcc0070fd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 3851505497
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f2c0c83f23fcb0fdc3040fdf3f003030c0cfc0304032
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 8971505497
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0320fc800e0304c3d00c0c3033f00fd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 10251505497
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7cfc00c0c3033f00c1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ef03bff20fcb3f23fc800e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14091505497
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc0307c3000c0c3033f30c1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce00380cecfc8ff2ffcb0ce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 15371505497
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307cfc00c0c3033f3c01
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2003b3f200cb0320fc8ff2
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 16651505497
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc0307c3000c0c3033f30c1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc3f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 20491505497
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00c83f200380c100c0c3033f00fd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21771505497
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3f0fc800e03380fd33f4cfc00c0c300304032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 23051505497
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7cfc00c0c3033f00c1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33800ecfc8ff2ffcb00e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 75513237
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 75513257
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f40320038001030400c00c0c30033003d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 75513277
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03200380c100c0c3003300fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 75513397
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c300c800e03380c10f040f000c0c3003300fd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 75513477
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30038032c0c8c0e03f40c1c3040fc00c0c30c3f30fd
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 203513217
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e03380fd00c0c300304032
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2827513217
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380c30f0c03d03f400100c0c300304032
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 4107513217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c0fd00c0c300304032
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 15627513217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e0f0cc3d00c0c3003040fd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 16907513217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0c00e303b3c300c80fdc3f40c100c0c30c307032
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 20747513217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce00380ce0f0c3c103f43f000c0c300304032
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 22027513217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e03383c30f040fd00c0c300304032
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 395513237
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20ff73fd00c8fc103f43c1c304cc1cf070fd
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3cecf383c3cc380ce003b00e0c3b0ce
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 395513257
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30ff0303030cccc0f3000c0c300cc0cf0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f073013330fccc0040c1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c833203c83fdccf40fdc3f73fd
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0cec03830ecc383ce
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 395513277
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c0ff0303333000c0c300cc0f30
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33040fdc3f40c13c30ccc3f330c1
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3c83f2cfcb33200cb0320cc80f2
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cf383c3cf0f0ce0c3b30e03383ce
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 395513477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330400fd0c3f3f0fc003043f3c3fcf33030000c0303003cc3ff3c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0ff3c3fc0380f0e00f0ff3f20003803f2000cbc0323cfc8f00e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3f00), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 459513237
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc04fcc0c04f010f330cc3330f0c0c3330c03333cc
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f20ccb3fd00c80f2c3f733d03f4fc10f073c10cf43fd
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c30f380cec33830e003b00ecc3b3ce
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 459513257
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30c380ce0f3b0c3
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 459513277
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd0ff73fd0cf733d3c040c1c3040fd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ec3c83f20ccb33203cb3f2
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3383cecf3b0c3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 715513237
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3003b0fd00c83f3c307ccc030700c00c0c3033300fd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 715513257
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f4032003bcf3
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 715513277
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c03803200383f303f40c1c304ccc00c0c30f3330fd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 715513477
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc0ec0c800e0fcf0fdc3040fdf3f003030c0cfc0304032
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 4619513217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00e03383f303f4cfd00c0c300304032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 5899513217
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 12299513217
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30338000ec003b30fdc03f430fd000cbf3c1ccf04f3c1c030400300c0c000c10cf0400fd
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3f03cf30f3fc3f3c0fccc3f300f3fff33cfcccff33f3ccc0f33c3ccccf330fccc03f3
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 17419513217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cfdf3f4032c3040fd00c0c3003070fd
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3333bcce0fcfff3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 18699513217
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800e33f7cfd00cb0c103f7c0100c0c3003070fd
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21259513217
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff033803200383ce33f43c103f43f000c0c300304ffd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22539513217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc0ce00c800e0f380fd33f40c100c0c300f04ffd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 843513217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f300c80fdc3f40c100c0c30c30400e
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3467513217
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 4747513217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcf00e0fccff300c80fdc3f40c100c0c30c30400e
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 16267513217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00c800e0fcfc3d00c0c3003040fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 17547513217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0383f33fcf032c3f4032c30403030c00c103f400e
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23947513217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0ce0f383f303f403200c0c30030400e
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1035513217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0fcc03200380ce03043c100c0c300fc00fd
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1099513217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e03383ce0f040fd00c0c300304032
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1163513237
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f70c103f7fcccf30fcc0307cccc330cccc03003030c000c03303cc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3c33800e0338ff20fcb3f2ffc83ce
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1163513257
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fcc00c0c3033300c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc0ce00c83f200383ce
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1163513277
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb0fdc3040fd00c8fccff30ccc00c0c30f3300c1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcf0ce0f3b00effc800e033b3ce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1163513477
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f200c80fdc3f70320304ffcfff0cfc00c0c30f3f30c1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f3b0cef33bc0e003b00e033b3ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 395913437
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03f300c3c03c30000c03030030c03330
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400c100334033c0ffc0003c030f00f3c
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c000e03038033203f340032030c80f32
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0c3f0300c0c330303c0c30c3
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 395969437
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c0300c800e03380c10f043f000c0c3000f00fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 395977437
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200380ce03043c100c0c3000f00fd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 395841537
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300c800e03380c100c00f000f03c1
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 4235841597
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c8ccf2003c80032300c8c0f200304033c30cf0003c000c00330300f00cc1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03c30c3cc30f300300c3830030030c0cc3
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 17035841597
noncomputable def c255tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f03cfc0f0c03c000c00330000f3c03c
noncomputable def c255tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800c103304f33cf0cf0333ccccf3f33c
noncomputable def c255tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c255tlll c255tllr
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc38f00efc03bfcf2f33c8fcf2000380cf23c3cbf0f2303c8f032fc0c800f2f03c8ccf2
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30c0cc33c30ff0c30f30c30c3fc00c00c30c00f330e3cc3bf30ecc00f30c3
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3ff3cff3f3ffccff033fcccff0f3fcf0ff0c3ff30ffcccff303ffc0fc333ffccfff0ff
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c255t⟩
theorem c255tlll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlll.values = true := by
  decide +kernel
theorem c255tllr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tllr.values = true := by
  decide +kernel
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c255tlll c255tllr (by decide +kernel) c255tlll_closed c255tllr_closed
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 18315841597
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200380c100c833230f033c00c033000f0f3c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc330fcf3ffc0c0c3300fc033c0ccc3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 459929537
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c0300380fd00c80ce0f040fc03043f000c0c3030f003d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 459969217
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300c800e03383c100c00f0030403d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 14539985217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1739993217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433d3f070c1330403d3c04301cc0733000c3030c3c00c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f030cc033c0f0c3cc3b00e0c3b0f20cc80f2003b0ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 14667969217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce0f383c103f43f000c0c300304032
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 14667977217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0338c030f040fd00c0c300304032
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21067841217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce300c3c100c00f00304032
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 715849537
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f3803233343cd00380c103f03fc0fc0030f0c0cf0c0f03c1
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21195873217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03f03fc3ce00380ce30cc3cd0f04ccd0fc0030f0c0cf00304032
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 715889237
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30ccccd00c800e0c300c100c3c3003c03c1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 715889257
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300c30ccd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 715889337
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30f30c03c303f0c3f030030c3c0300c0c0f030330c
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3200cc833cd0ff3400320030430cd3f330f3cc3ff303ccd
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30f0cc3333000380c0e0c0cc3f33
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 715889357
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3000383033000c8300d0c334033203004030c00004000c000c0f0303c03000c1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 715889377
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc30330cccc0c320cf343fcd000c8000e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 715889457
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c33333403200380c1c30433c00c3c30ccf0cc1
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 715889497
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3003bccd00c8c330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 715897237
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c307cc010030700c13c0300c01000c3c0303c0c30c01
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc000ef00383033c00c80332c0c3430cd000cb0332
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 715897257
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1c3007cc0100307c001000c0f0303c0300c01
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0cc8000e0c0cf0032c0c3430cd000c80332
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 715897277
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030df0c340c01000c0f0303c030fc01
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332000cbc03200cc8000e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 715897337
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc30f300cc830cd000c8000e00304f00c03004000c000c0f0300c030030d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 715897357
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3000383033000c8030d0c3340332000340c0100304f00c000c0f03000004300d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 715897377
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400c100c34c30d030043c01000c0f0303c0333c01
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300038300e300c8033230ccb300e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 715897437
noncomputable def c279tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c279tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c3ffc3fff03c0f0f3f0fc3c0fcf0ff3c3f3f0
noncomputable def c279tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c279tlll c279tllr
noncomputable def c279tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfc3c3f3f0fc3f3f0ff3cff0f0f33cfccf3ff3c
noncomputable def c279tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d00304000d0c0340001fcff0fffcffff00c01
noncomputable def c279tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c279tlrl c279tlrr
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c279tll c279tlr
noncomputable def c279trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d0cc34f30dfcc37fc0d030343c0d3f034030d
noncomputable def c279trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0f334fccdff334f0cd3fc37ff0d0c337f0cd
noncomputable def c279trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c279trll c279trlr
noncomputable def c279trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xe030c8033203ccbffcdfcf343fcd3ff340032
noncomputable def c279trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3cf30cfcc3f330c0cc3c330cccc30f3
noncomputable def c279trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c279trrl c279trrr
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c279t⟩
theorem c279tlll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlll.values = true := by
  decide +kernel
theorem c279tllr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tllr.values = true := by
  decide +kernel
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c279tlll c279tllr (by decide +kernel) c279tlll_closed c279tllr_closed
theorem c279tlrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrl.values = true := by
  decide +kernel
theorem c279tlrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrr.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c279tlrl c279tlrr (by decide +kernel) c279tlrl_closed c279tlrr_closed
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trll.values = true := by
  decide +kernel
theorem c279trlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trlr.values = true := by
  decide +kernel
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c279trll c279trlr (by decide +kernel) c279trll_closed c279trlr_closed
theorem c279trrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trrl.values = true := by
  decide +kernel
theorem c279trrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trrr.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c279trrl c279trrr (by decide +kernel) c279trrl_closed c279trrr_closed
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 715897457
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc0100304030dfc0040c01000c0f0303c0f0fc01
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 715897477
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x215bbb985cc856e3e6173175bbb985cc856f3e626e215bbb989b85d6f3e626e175b8f985cc856e3e626e355b800058c5d6e3e626e187480001800000000060167480001805d6e000163175bbb989b8
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x355bcf9872d5d6f3e61cb615bcf9872d856eee61cb755b8f9872d5d6eee61cb755bbb9872d5d6e3e61cb6eb38003e25230e000f896b75807cc1d856f3e617300000003201011801f307615b8f9872d
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605193270732) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4600003820008ee621a6b758000382baebcc4f97490af30ee5d26abcc3b97490af313e5d012189f315404d61dcc55add789f3156b75e1dcc550008ee621040024f9884101218773156ebaf30ee5d
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaebcc4efcc90af313bf3baebcc3afceeba8003bf326aa000efcc90af30ebf3bace000120eb75e27cae2012189f2b8ab75e1dcae2add601f2b8804d007cae201218772b888c38000483
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872462) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553225521) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313e61dc00f93e61dcc0f98e627cc380018000), (unpackWindows 14 3 5 0x4d6ab7856ebadc9aa9215baea024004656eb230f759c0020000), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605193270732) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872462) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553225521) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part111

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def c282M : Machine 4 := unpackMachine4 715897497
noncomputable def c282tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ebbf27c9b8856fc9f26e215b807c9b8baefc7726e215bf1dc9b8baee000163355b800058c000000006018748000180bad20000602ebb807c9b8
noncomputable def c282tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd6000f894046007cc1d230e000f8957758003e25baefc9f173215bf27c5cc856e01f1732ebbf1dc5cc856fc7717300000003201
noncomputable def c282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211428087244) c282tlll c282tllr
noncomputable def c282tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ee6210615bf27c72dd56fc9f1cb40020f98d31856fc771cb755bf1dc72d856e01f1cb755b807c72dbaefc771cb6ebbf27c72d
noncomputable def c282tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x242aee3b9749aa8f8ee5d5dd6ee3b976b75bb8ee5d5dd63e3b976b758f8ee5d0121c77315404d71dcc550121c9f315490a8f8ee5d
noncomputable def c282tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620333121) c282tlrl c282tlrr
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211428087597) c282tll c282tlr
noncomputable def c282trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x242aee4f97490a8f93e5d5dd6ee4f976b75bb93e5d26ab3e3b9757758f93e5d5dd73e3b976b75cf8ee5d242b3e3b976b758f93e5d
noncomputable def c282trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd6000120c04871dcae20121c9f2b888c3800048301180000e08002000060eadd73e4f97490acf93e5d0008ee621a404d007cae2
noncomputable def c282trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612172574301) c282trll c282trlr
noncomputable def c282trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd73e3afcd775bb8ebf3add6ee3afcc90abb8ebf35dd63e3afceb758f8ebf35dd6000efceb758003bf326aa000efcc90a8f8ebf3
noncomputable def c282trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x242b3e4efcc90abb93bf35dd73e4efceb75cf93bf3242a3e4efcd775bb93bf3242b3e3afcd7758f93bf3add63e4efceb75bb93bf3
noncomputable def c282trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986562087923) c282trrl c282trrr
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478666883) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 664305987165) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ee007c9f26ee4c7c9cf8e771c3e380018000), (unpackWindows 13 3 5 0x9ad56f0adeebb9355242a024004656eb5dd6461c0020000), c282t⟩
theorem c282tlll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlll.values = true := by
  decide +kernel
theorem c282tllr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tllr.values = true := by
  decide +kernel
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211428087244) c282tlll c282tllr (by decide +kernel) c282tlll_closed c282tllr_closed
theorem c282tlrl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlrl.values = true := by
  decide +kernel
theorem c282tlrr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlrr.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620333121) c282tlrl c282tlrr (by decide +kernel) c282tlrl_closed c282tlrr_closed
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211428087597) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trll.values = true := by
  decide +kernel
theorem c282trlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trlr.values = true := by
  decide +kernel
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612172574301) c282trll c282trlr (by decide +kernel) c282trll_closed c282trlr_closed
theorem c282trrl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trrl.values = true := by
  decide +kernel
theorem c282trrr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trrr.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986562087923) c282trrl c282trrr (by decide +kernel) c282trrl_closed c282trrr_closed
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478666883) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 664305987165) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 715897537
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc100ff00c0100304f03c000c0f03003fc030fc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300f380fce0c0cc000e0c334003200cc800ce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 715897557
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30f3000c803320003800c100c34f03c000c0f0300300430cd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 715897577
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3400c1c0304030d030070c01000c0f0303c0f0cc01
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33003830ce0c0cf0332000cb003200cc8000e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1995905217
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc38c33c0380f2003830e33370c13307c3000c30300304032
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 3275905217
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c30e03c800ecc3b0c1333700100c3c300304032
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 4555905217
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c30e03c800ecc38ccd00c80c100c3c30c307032
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 9675905217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0f2003830e0034ccd00c3c300304032
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 10955905217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e0c38c33333403200c3c3003040f2
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 14795905217
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e0c38c33333403200c3c3003040f2
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 16075905217
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c3c30f0070c1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fff0e30cf30ec3c800e0c38f0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 17355905217
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f334032f0cb0c100c3c300304ccd
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e003830ecc3bf0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 18635905217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbccd00cb0c100c3c300304ccd
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e003830ecc3bf0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 23755905217
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc00e0c380ce333403200c3c3003040f2
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1995913217
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330c3c03200380ce03043c100c3c3003c0ccd
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3275913217
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e30ccccd00c3c300304032
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 4555913217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3303c800e303cccd00c80c100c3c30c307032
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 10955913217
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f3300c3c3033000c80c32000383333
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 16075913217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f003b00e30cccc133340c100c3c30c304032
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 17355913217
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc330038c33f0fccf200cbc323334030f0c00c1f337cf2
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 22475913217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf340cc10033430cd0cfc03ff0000c0f0300c3c000c1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00ccc0f330c0fc030e000c800f2000383033
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 23755913217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f0c0fc033f03338030e003383033033c80032003c800c1000c0f0300c334000e
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 715929537
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c330038cfd00c80ce0304cfc0ff03f000c3c30f0f03c1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 715969237
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfd00c800e03303cc00c3c3000300c1
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 715969257
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce03f40c10f043f000c3c300f30cfd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 715969277
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e03380c100c3c300f30cfd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 715969397
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ce30cc00e0ff403203383c10f300c10fc0030f0c0cf03fc0cfd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 715969437
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38c33f3f40c133f40323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 715969457
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300ff0cfd
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 715969477
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338c3300c800ec0380c1c3043fc00c3c30cff0cfd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 715969537
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c3300c800e03380c10f043f000c3c300ff0cfd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 715969557
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce03043c100c3c300ff0cfd
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 715977217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce0f04cfd00c3c3003043fd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 715985217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300380ce0f38cfd00c3c300304032
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 4555993217
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00380ce30cccfd00c3c300304032
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 16075993217
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e30cccfd00c3c300304032
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 17355993217
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc038cce30cccfd00c80c100c3c30c30400e
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 18635993217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff003bcfd00c80c100c3c3033f4c33
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21195993217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc3ff00380ce0f383c133f43f000c3c300304032
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 22475993217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330ffc00e03383ce0f04cfd00c3c300304032
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 23755993217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcc3303383ce33fc0320fc80c100c3c3033f400e
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1035873257
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc03200380ce03043c100c00f0033000d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1035913257
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc03200380ce03043c100c00f0033000d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 1035969257
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00f0033003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 1035993257
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f300380ce0f383c100f40cc00c03f00304032
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 6155841297
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c00e033803303043c100c00f00330032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 2315841337
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c10c304c330003300330000c0c030c0cc300cc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f00c3b030e30c3b00f20003b00320f3040032003c8c00e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 3595841337
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c3304c0010030700c130cc000cc000c00330c0cc300cc
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c03c030ec0c38c30e003cb00f20f3040032c00c8000e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 17675841337
noncomputable def c330tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14dba64f934002127caaa00084b12aa80414993e4d2edb800991c00000000600045000991c536e00264700020132aa8
noncomputable def c330tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edba658934bb6f893e4d01052658934536e99624d0105624f9340414f93e4d14dbbe4f934bb6ef93e4d14dbe24f934
noncomputable def c330tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220057684276) c330tlll c330tllr
noncomputable def c330tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b76c9f2c5c829a04cb171b768132c5c829b27cb1714dbe258934536ef9624d2edbbe58934041589624d2edbe258934
noncomputable def c330tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000050e01140000e094db8000382bb6e0000e080003e558416ddb2c4b1700000003201000099560440006255841
noncomputable def c330tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243796479068) c330tlrl c330tlrr
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70127028532) c330tll c330tlr
noncomputable def c330trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x105624f6ca0414f93db294dbbe4f6cabb6ef93db294dba64f6ca536e0025b2aedb80096ca0414993db2aedba64f6ca
noncomputable def c330trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14dbe2586ca536ef961b2aedbbe586ca04158961b2aedba6586cabb6f893db2810526586ca536e9961b281053e586ca
noncomputable def c330trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1433414203082) c330trll c330trlr
noncomputable def c330trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b768132bbf829a0002e9db768000ba7829a04caefc8a38000483002004c955800849f255600212c49559b738000483
noncomputable def c330trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b76cb127e3829b27c9f8db76c9f27e3829b2c49f8e0a681327e36ddb27caefe0a6cb12bbf6ddb2c4aefdb7681327e3
noncomputable def c330trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243795299263) c330trrl c330trrr
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220120635082) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061692618) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18961f2c2658962527c8099624f7c9e993c0048000), (unpackWindows 9 3 5 0x5db7536e0041b76c14d041402280020000), c330t⟩
theorem c330tlll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlll.values = true := by
  decide +kernel
theorem c330tllr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tllr.values = true := by
  decide +kernel
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220057684276) c330tlll c330tllr (by decide +kernel) c330tlll_closed c330tllr_closed
theorem c330tlrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrl.values = true := by
  decide +kernel
theorem c330tlrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrr.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243796479068) c330tlrl c330tlrr (by decide +kernel) c330tlrl_closed c330tlrr_closed
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70127028532) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trll.values = true := by
  decide +kernel
theorem c330trlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trlr.values = true := by
  decide +kernel
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1433414203082) c330trll c330trlr (by decide +kernel) c330trll_closed c330trlr_closed
theorem c330trrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrl.values = true := by
  decide +kernel
theorem c330trrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrr.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243795299263) c330trrl c330trrr (by decide +kernel) c330trrl_closed c330trrr_closed
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220120635082) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061692618) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 18955841337
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc0c30f0cfc30c0c00c03300033c0c
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80320ccbfccf3303cc3f300c1
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc33003830e30ccf33
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 2315841357
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c070cc00c30300330301
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e30cf0f2330403203c800e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 3595841357
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0038c3303cb0c100cb0f23c04301cc070cc00c00ccc0040c1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4875841357
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0038c3303c8032c0cb0f203073013c070cc00c00cc0c070c1
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 16395841357
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c00ccc330301
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e30cc0f2c304032c0cb0f2
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 4875841397
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c8c03200f040032003c80ccc3333000cc000c00cf03033000c1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0cccf3333cc03c3033cc0cc00ce00038030e033380333
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 16395841397
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fd2000038201140000e095aba6936790000000c804000533120166ae9a4d9e55a7a693f74669e9a4fdd1fd20009a1c000000006000002699890011400268734fe8000201
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8ad527ebbfbb3549faefd9a78000ea7d3fa04d264d5a78000ea7000804d32ac0450134d66e90e000120c8ad00097d200089a6551b5760134d4ebb340025f488a38000483
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872206) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x269902689a4c0048000), (unpackWindows 12 3 5 0xd3fb76688ad335756aecd3d5a7eaec0114fe900020000), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872206) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 17675841397
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c80cf2003c8f032fc0c8f0f200f07f0cc0030400cc000c00cf03c3300032
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfff03f00ccc303f0ccfc0cce0c0cc030eff3c8000e0033bf033
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 18955841397
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3830e03383f200c833203c800e
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 1035897437
noncomputable def c340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f0f03cfc0f03c3c3ffc3fff0ff3c0f3f0fcfc0303c
noncomputable def c340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c340tlll c340tllr
noncomputable def c340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc033f000fc0c3f0f0fc0fcf0ff3c0ccf0f33cfccf3ff3c
noncomputable def c340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff00ffc0fff0fffc0cff0f3fc3f3f3fcfc00ff3f3fc
noncomputable def c340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c340tlrl c340tlrr
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261180) c340tll c340tlr
noncomputable def c340trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc0d00c340c0d0f034fc0d0c034f00d0300400c100037f00d
noncomputable def c340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33430cd3c337f0cd0fc34ff0d3cc37f30d03c37ff0d
noncomputable def c340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c340trll c340trlr
noncomputable def c340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccbffcd000c80c32fcf343fcdff33433cd3cf34ffcd
noncomputable def c340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30f0cc3333000380c0e0c0cc3f33
noncomputable def c340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c340trrl c340trrr
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c340t⟩
theorem c340tlll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlll.values = true := by
  decide +kernel
theorem c340tllr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tllr.values = true := by
  decide +kernel
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c340tlll c340tllr (by decide +kernel) c340tlll_closed c340tllr_closed
theorem c340tlrl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlrl.values = true := by
  decide +kernel
theorem c340tlrr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlrr.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c340tlrl c340tlrr (by decide +kernel) c340tlrl_closed c340tlrr_closed
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261180) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trll.values = true := by
  decide +kernel
theorem c340trlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trlr.values = true := by
  decide +kernel
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c340trll c340trlr (by decide +kernel) c340trll_closed c340trlr_closed
theorem c340trrl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trrl.values = true := by
  decide +kernel
theorem c340trrr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trrr.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c340trrl c340trrr (by decide +kernel) c340trrl_closed c340trrr_closed
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1035969437
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0320038cfdfff00c1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1035977437
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e0ff403203380c10f04c3c00c3c3003f0cfd
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1035985437
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce03f00c100c3c3030f0cfd
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1035977457
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f04c3d00c00fc03040fd
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1035841537
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce03043c100c03f003f0032
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1035841557
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc00e03383c100c00fc0304032
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 6155841577
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040320f073c13f070fc03070f000c00f003f30c1
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c03330cf00f00380cecfc8ff2ffcb0ce
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15115841577
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3040320fcb0fc00c3c3c03f00c1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fccceffc800ec03bcce
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1035841597
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fcc00e03383ce03043c100c03f003f0032
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1099849537
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c100c00f000f00cd
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1099849597
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e0338c330f040cd00c003c0304032
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 21579873217
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0338c330f040cd00c00f00304032
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 2379889217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333043cc10c3040cc1c3304c330003040330000c0c030c0cc300c1
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f00c3b030e30c3b00f20003b0032c03340032003c8c00e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 3659889217
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001cc0733000c0c300cc0f30
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3730d33073c1c0340cd
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800e0cc80f20fcb00e
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4939889217
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c13304f3000c0330ccc00c1
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb33203cb0320f373cd00c8332
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33830ecfc800ec03b30e
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 6219889217
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f040c1c30733000c03303cc0cc1
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3383ce0c3b30e03383f20038332cf3403203cb00e
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3333cccc3300cf0330ccc0f3
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 2379897217
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30730100c30300c04f01
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e30cf0f2c33403203c800e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2379913217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03340032333043cc10033430c10330400c1000c0c030c03070cc1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccc030ec0c38000e003cb00f230038c30e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1099929537
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c3300c800e03380c10f04c3c00c03f003f00fd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1099969217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce0f040fd00c03f00304032
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1099977217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc00e03380fd00c00c10f04032
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1099993217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce0f38c3303f403200c00c10f0400e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 2507841537
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0338c3303043c100c00f000f0032
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 3787969217
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0338c330f0403d00c00f00304032
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 8907841477
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3cfcf00c130f3c3c00c033000f033c
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbf32f0c83323cc80f2
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0ccf33003830e30cff33
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff03cf0ffc3cccf
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15307841537
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0ff00380ce0f380c10f04c3c00c03f003f0032
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21707841217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0ce0f38c330f0403200c03f0030400e
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 22987841217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc03200c00c10f0400e
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 76705437
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f0033c03cf033f0000c030300c3c03ff0
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c000e0030c033200f340fcd000c80f32
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 76713437
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c300c800e03380c10f040f000c0c3000f00cd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 76785437
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003f700fd0030703fc30ff300c1cc3f0f03c0c3f3f030000c03030000f003fc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c00c3c030f0fc30cf3b000e30338c3f200fcb03f20003b33ce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 9036641477
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0323c040c1c3070fc0c0703c00c003c03f3301
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0f0f3c33f0c0c3c30c00e03cb0f23038cc3
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 20556641477
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00380ce0f383c100c803c00c03f00304c32
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 21836641477
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e03380c30f0403200c003c0304c32
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 7820745217
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf40fd00f703d0cf40c1c30733000c03303cc0cc1
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb3323cc80f2c0c8c320ff73fd00c8332
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383ce3c380cec338c0e0c3800ecfc8ff2c03b30e
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfc3033f0cf330c3c33f380c3c30f3c3
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 20620745217
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00380ce0f3803d00c80c100c03f00f04c32
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 14348705217
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0030400cd00f3433f0000c030300c3c03ff0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc003f00cfc00c300cc80f32000380cc3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 14348713217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 14348769217
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00380ce0f383c103f43f000c0c300304032
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14348777217
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380c30f040fd00c0c300304032
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 716769297
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04ff030303f000c0c30cfc00c1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc3cecf3b03300380ce0ff73fd00cb0ce
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 716777297
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030330c1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0cec3f4032003b0ce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 716705437
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c13337ccdf0f0cfc00c3c3030f3cfc
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff303cc3f33fccf0ec3c800e0c3bf0e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 716785437
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e03383ce0304cfd00c3c3030f0032
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 21196641477
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccff333800ec0380f300c80c1c3043fc00c0c3ccff3c32
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 716689497
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cc00ef334032f0cc0c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 716697497
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e6e39ce7c239b80039f08e6e01ce7c00088f8ccd400000000603794800018001360003270008cf8ccd4
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x47339cf97411c8073e5d047239cf9749bc8003e250000000c804000719c2010001c671c440004f8ce45
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447005661680) c387tll c387tlr
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c6562ec11c8e7cbb3047339f2ecc0020007dab26f2000120c0007195893047201f2ecc0024f8caf200083e32bc80070f8caf201140000e080088e7c665002339f19940020f8ce6d000800014380074f8caf2
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20804257381) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273e0e7c00f939cc73980739f183e300018000), (unpackWindows 6 3 5 0x4d9379047200440020000), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447005661680) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20804257381) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 716777497
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3cef0cc00efff403203383fd33f7cfd0304030f0c0c3c0f04ffd
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 716785497
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe33f7cfd00c80c100c3c3030f30c1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccfcec3383cecf3bfce
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 780769397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c00ccc3330c1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff3303cf333003b00e0cccf33
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 14988697217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c100c340f0d3cfc0fff0000c0f0303c3c00c01
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc0cf30c0fc333f03cc8000e0ff34003200cc800f3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 14988777217
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00380ce0f38cfd0ff40c100c3c300f04032
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 14988785217
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0ce0f380f333f403200c3c30030400e
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21388641397
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce003830e03c80320cc83f203043cc3f300cc00c00f033303c1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fcff330fccf30ccc0f30fcc33f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part111
