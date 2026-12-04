import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c0M : Machine 4 := unpackMachine4 714308837
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334cf13037c0d30300f100c303030c30f1
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc0e00cc0f33c0800ec008302cc0b00e
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 714308857
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4c0dc0c4c3100c0c303033c31
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf00e00cc0f33c0bf020008302cc0800e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 714308877
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230340cdc3340f100c0c3030330f1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c0b00e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 714308897
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230340cdc3340f100c0c3030330f1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 714308937
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200380f1303400c00c0c3030300cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 714308977
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e03c4c0d00c0c3030300cd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 714309057
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200380f13034c3c00c0c30f0c40cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 714309077
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc33400203c70f100c0c3030f0c0d
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 714309177
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e0338c0d0334c3c00c0c3003c4002
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 2314308817
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e0c38c0d33340f100c00f00fc4002
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 395909197
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c3320038f033c340f1303403c00c03300cf0032
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1995908817
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c4c0df0340f100c3030f0c30f1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0c3b30e30cf00ec0c80f20038c0e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 3275908817
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c30c0c40f1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cf0efc38c33c03830e03cb0f2003b30e
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 4555908817
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc38c33c0380f2003830e00c8c0d33340f100c3c30c3c7032
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 9675908817
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f03c800e0c38c0d33340f100c3c300034032
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 10955908817
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0f2003830e3034ccd00c3c3003c4032
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 14795908817
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc0f2003830e3034ccd00c3c3003c4032
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 16075908817
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323034ccdf3340f100c3c30f0c70f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3c3bf0e30cc30ec3c800ec03b30e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 17355908817
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbccd00cbc32c3c4c0d00c3c3003c4ccd
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc38c33f0cf30e003b00e0c38f0e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 18635908817
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23337ccd00cb0f100c3c3003c4c0d
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc38c33f0cf30e003b00e0c38f0e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 23755908817
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f003830e0338ccd00c80f100c3c3030340f2
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1035908937
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc3320038f333c340f130340cc00c03300f30032
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1035908957
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c00ccc330f31
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c038c0ef03b0323037c0d00c800e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 8907908817
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff30cc8f0d00c80f100c0330303400e
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 76709037
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c33200383cd3c340cd00c80f100f033c33c003030c0f303fc0c0d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 14348708817
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc3320f340320038f0d03c4c0d33c003030c0f303fc00cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 460708817
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c34cf100c033103c4c0d
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc0e030f33200cb0320cc800e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 716709037
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f13034ccdf0f0cfc00c3c3030f3cfc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc0f30fccff30c38f0e03cb0f2003bf0e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 207428817
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c032003830e0fc4c0d00c00f003c4ccd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 717028877
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334ff10fc73f13034c0c03c40f000c0c30c3c30f1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf0e0c3b30e00ccf020038302f337002cc0b00e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 717028897
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334ff10fc73f13034c0c03c40f000c0c30c3c30f1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033cc38f0ec0cc00ec03b302f3343023c0830e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 717029077
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130f00f1c3c40f000c303030c30f0
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d0337ff10fc73f13fc4c0d
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efc0800ec03b302f337c020c08f02
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff0e0c3b30e3c38033
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 717029097
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd30340cd3fc43f1cfc7ff103c70f030f3c3000c0c3003c30f1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3fc3b30e3c38033c03bf02003b302f3343023c0830e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 717188817
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038c0d00c0c3003c40cd
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 717348817
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c20038c0d00c0c3003c40cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 717508877
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030330f1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c0b00e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 717508897
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030330f1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 717509077
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230340cdc3340f100c0c3030f30f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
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
noncomputable def c38M : Machine 4 := unpackMachine4 717509097
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33430203370cd33340f1c3c7c3000c0c3030f0c0d
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033f0cc30ecc3800e3c0bf02c038f0e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 717828817
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3330c080cd0f3400e3034ff003c4f3000c0c3033c0f0d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 717988817
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040000f16281aaa201b5b82aa88dad6e0aaa2d6b5b800a88db89d802a2d6e2762aa88000180000000006000a8800018002a201e2762aa880036e0
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb57807834d2d5e36e0d34b5535adc4500143c4f1140053713c452d54000f114b55006dc45000a0000c34b57800030d0014000f114b550dadc45
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82928257) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a01e2ca805a8db8b2a0000001945800062c8516000001e2ca805a80037e1016a3c4df840028078ad9000a3c59154002b716455000b89e2b6405ab7137e1
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x50f168a30014dc5a28cb55007889b2d5436e226cb5535b889b016adc194f8005000089b000189e2ca805a800653e016a3c194f8b55000089b
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24349739818) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779458675533) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62786b7036e003c37161e2cdc4c789b5ad1b5a01b40018000), (unpackWindows 5 3 5 0xb52d5400280028000), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82928257) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24349739818) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779458675533) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 718788817
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334c0df0340cdc3c4cf100c0c3003c7cf1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cc00eccc8f32fccb00e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 718948817
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0ccb0f100c0c3003c4c0d
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cc00efcc8cf2f3cb00e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 719108877
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c833233340cdc337ccdc3c7c0c03c7c3000c0c303030c0d
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc03330cf0f33c3830ecc3800e3ccbf32c03bf0e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 719108897
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230340cdc3340f100c0c30f0330f1
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cf00e3ccbf320038033
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 719109077
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c833233340cdc337ccdc3c7c3c03c7c3000c0c3030f0c0d
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc033f0cf0f33c3830ecc3800e3ccbf32c03bf0e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 719109097
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33233340cdc337ccdc3c7c3c03c7c3000c0c3030f0c0d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300cfc33c3cf30e3c3b00efcc800e0c3bf0e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 719428877
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd00fc43f0c003c4300d0c03033f00ffc030f0000c03030033c0330c
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cf300c38cff2000380033333c80f32303c8c03200f340fcd00cc8c3f2
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 719429097
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333ccc0f3f03c0ccf00cf0000c03030fc0c0303c
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323c337f0cd0f33400cd003c403f10c03430cd
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000ccf033fc0ccf30e00c38330eccc3bf30e
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cfccf33f3cc0cf3f03ccf0f3fc3ccccf3
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 719588817
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3330cc80cd0f3400e3034ff003c4f3000c0c3033c0f0d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 719908857
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb00cd00ccb300df03c4300d0033700f1fcc3000f1ccc3000300c0c0330c3cc30c0f1
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3c00cfc00e000cf000ef0cc8000e300380cf3
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 719908877
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33200ccb03320033700f10c03700cdfc333f30c3c330330c000c03030ccc3000f1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3ff3cfccf33f3cc33f3033cc0033c00cf000ef03c8000ef003b0cf3
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 719909037
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33c0c3f0333ccc0f0f03ccccf0f0f0fc3c0f030000c03030fc0c0303c
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3403323c33433cdccf3700cd0c334300d003c700f10033730cd
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c383f0eccc380f0ec3c3b030e30c3b000e30cc8000e00c38330e
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fccc3f30f3cf3cf300fcc0cf3c33cf00f3000cc00f3303ccccf3
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 719909097
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33403320c03400cd3c337f03c0ccf3f030000c03030cc0f000f1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033cff033303cfc0f3fcc3800330cc3b330e3cc38f033
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 845829037
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3433c03c4c0d33c0ff000c0c303cc003c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f0800e00ccf020f34c020c08cc2
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 845829137
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19150006dd40001c96eec00060006dc400197e4b7100c8dddbba8000000006000005f981800322036eea000000dbbb0
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280db45d000b7e610340061b77e450018eddf9140004b772810000000ca04000730328100006ddca04002800040d
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723740384724) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc8800656e00012da18580006efcc320323bbf2588000730861603220000c0a2aa8000302000000218580001b68616
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6455bbf2b2c00600db8a30019c96e28c00600008a38aaa6ddddca2aabb7777264540002a6c0065f988a3
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53921523054) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791000157) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bbf392ddddb01b77e61dbb9b77bf25bbb80030000), (unpackWindows 4 3 5 0x32200319150000), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723740384724) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53921523054) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791000157) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 845829177
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3333308f02030800e3c340f1303403c00c03300cf0c02
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 845829197
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38c0d30080f100c003cc0f30f1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033303bc0e00cc0f3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21326308817
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03400f100fc4300dcc3c03cf0000c000f00c3c33cf0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0b3c0203c083f020c00b30020f33403cd30f343c02
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf3cce000ccc03300c383f0e00038300e0f03b30ce
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300fc0c3f330fcc3f333ccc00f3033cc003f
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 846628817
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cf0330c3b00e303b30e30c8c0d33340f100c3c30c3c400e
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 847428937
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3333fc8f3233c800e3c340f130340cc00c03300f30c32
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 847428957
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c00ccc330f31
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cc00e3037c0d30cb00e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 847428977
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c803320f334300d0c3343032003c40ccc3333000cc000c00cf03033003f1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc030e0cc38300ecccc8000ecc03b330e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 847429037
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f130340fc00c3c3030f30fc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0cc30e003b00e303b30e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 847429157
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3373f13fc4c0d03c70f100c00fcc3f03f1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 847588817
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3333fc8f3233c800e30c80cd0f34c0d00c00f13c34332
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 8527908817
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccff200383333cc8f0d30c80f100c03303034cf2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 21327908817
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff1ccfc03ff0cffc33cf000fc330f0000c030f00f3c033f0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3200038303203cc83f3203f34cfcd00f34c3cd0cf343fcd
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33033cf33ce0ff3b3fce0f33b3cce0fc3830cecc33833ce
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff033fcccff300fccf3f30fcc0ff333fcc00ff
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1166629077
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf233cbccd3034ccdf0c8cfcf3f0c3c00c3c30f0f00f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cfc0e0c3bff20fc8ff20038f0e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 730308877
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203c70f100c0c303030c0d
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 730308897
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203c70f100c0c303030c0d
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 730309077
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080cdc33400203c70f100c0c3030f0c0d
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc0800e0c0b3023c0b00e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 730309097
noncomputable def c72tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16dfb3ccb8aaf7c77b2e2abdf33ccb805b7ccf32e2abdfb3ccb801b600026c2abd807ccb800000000602ab48000180aaea000163016d807ccb8
noncomputable def c72tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaebc77979016af33c5e4aaebecf179016afb3c5e4aaea01f179016a807c5e4aaf7e77b2e016df9decb805aa0001732abaf33c5e4
noncomputable def c72tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98232560824) c72tlll c72tllr
noncomputable def c72tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3e679b40030013e6d5d563e679b6d558f99e6d000a00018357558003e25aaebe77979016af9de5e40000000ca06d558003e25
noncomputable def c72tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5aa01f1cb8000000c816000009f2c6aaba807c72eb556ef679b400b3bd9e6db5579e679b400b6799e6d5d56ef679b40000190302
noncomputable def c72tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603607830125) c72tlrl c72tlrr
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97427252708) c72tll c72tlr
noncomputable def c72trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb0f8ef565d579e3bd5816af9de72e5d563e3bd5ad558f8ef56aaebc779cb816af1de72e05abccf1cbaabafb3c72e05abecf1cbaabaf9de72e
noncomputable def c72trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb556000120c00071deb5a0001e77ad697558000483002cef3bd58000733cb5a002d9e3bd59755bbcef56b556ef3bd580007b3cb5a
noncomputable def c72trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115436273494) c72trll c72trlr
noncomputable def c72trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d56ef66bcd755e799af3b5579e66bcc00b6799af35d563e66bced558f99af35d56000ebced558003af3002c004ebcc00b0f99af3
noncomputable def c72trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cef3b7ec00b678edfb5d56ef3b7eed55bbcedfb002c3e3b7ed755e78edfb002cef66bcd7558f8edfbb5563e3b7eed55e78edfb
noncomputable def c72trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115390442227) c72trrl c72trrr
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805359043) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936402069294) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1e77b8ef7b3ce67801f1dece7991f32004dde7678e1f1c00300018000), (unpackWindows 7 3 5 0x5816ad575b556baac0030000), c72t⟩
theorem c72tlll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlll.values = true := by
  decide +kernel
theorem c72tllr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tllr.values = true := by
  decide +kernel
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98232560824) c72tlll c72tllr (by decide +kernel) c72tlll_closed c72tllr_closed
theorem c72tlrl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlrl.values = true := by
  decide +kernel
theorem c72tlrr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlrr.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603607830125) c72tlrl c72tlrr (by decide +kernel) c72tlrl_closed c72tlrr_closed
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97427252708) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trll.values = true := by
  decide +kernel
theorem c72trlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trlr.values = true := by
  decide +kernel
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115436273494) c72trll c72trlr (by decide +kernel) c72trll_closed c72trlr_closed
theorem c72trrl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trrl.values = true := by
  decide +kernel
theorem c72trrr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trrr.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115390442227) c72trrl c72trrr (by decide +kernel) c72trrl_closed c72trrr_closed
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805359043) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936402069294) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 731908817
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330c38c3300c8ccd3f3400e3037ff003c7f3000c3c30f3c0f0d
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 92709037
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c33200383cd3c340cd00c80f100f033c33c003030c0f303fc0c0d
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 92709097
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c800e3038cf1303403c00c303003c7c0d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 14364708817
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc3320f340320038f0d03c4c0d33c003030c0f303fc00cd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 476708817
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0320038c0e33c4c0d00c033103c7c0d
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 732708837
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cfc0d00c800e03c4cf100c30303030c0d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 732709037
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc00e0c38fcd3c34ccd00c80f130f0f3cf3c0030f0c3f30ffc0c0d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 732709097
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0343c0d0f0f3fff00c0f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc000e03038ffcd3f334f3cd000c8330e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2204708817
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c0320038c0e33c4c0d00c303003c7c0d
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15004708817
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc00e3f340320c38f0d03c4c0df3c0030f0c3f30ffc0ccd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 733188817
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3020038c0d00c0c3003c40cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 733508857
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f300c08300d00334000efc0c730313c0c4300c000c03030300c400f1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 733508877
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30334c0020c03400cdc0337300c003c73030000c030300c03300f1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ccc0f3c00ccc033003cc000ec00383302c0c08c302ccc080033
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 733508897
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400f10c034300c000c03030cc0c3300c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ccc033003cc000e00c083302ccc080033
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 733509037
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003c4303c3cfc0fff00ccf03f303c3c0f030000c030300ccc0fcf0
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033cc003300c380f0e030cc3fcd00c080ccd0033430cd0cf34000e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 733509057
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0cd0c0800ef0c40f100c0c3030f0c0d
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 733509077
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400f10c034303c000c03030cc0c3303c
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cfc033003cc000e3c00803023cc080033
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 5853988817
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1f0c703130c4f313fc3f3033c3c3000c0c303cc0031
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370cdfc340cd3334c0df03400df3c7ff1c034f0d
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e3c0bf02c03bc020c0b002ff34002300b302
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f0ccf333c03f03330cff0ecc38f0e00cfc33
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 18653988817
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37cf13cc7f3103c7ff1
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef03bfcd3337ccd3f34302
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccc03f30ffc33fc3803330ccf33
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 5854788817
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0cc800e3038c0df0340f100c0c3033c40cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8414788817
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0cc800e3038c0df0340f100c0c3033c40cd
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 18654788817
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d3034cf13fc7c0dffc3f30f3c3c3000c0c303cc00f1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3300fc0330c38f0e30cc3320038fcd3337ccdff34c0e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 21214788817
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c43f130340f000c0c303cc00f1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303830e00cc332fc340cd333400e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 5854948817
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccbf332f033403320ccc8300d003373030000c03030003c4c0cd
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03cc033f00cc300f3c03bf00e3c3cbf0f2000380033
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 18654948817
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf00ccc03f30000c03030fc0c0f0f0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff340ccd0cf34f3cd0c03400cd3ffc3fff0003c4f0cd
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f30e03c383f0e00038f00e00cc830f20f3c8330e
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3fccc303f030fcf3333c0cc0c330cccc3f33
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 735108857
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc30f300cc8300d00334000efc0c730313c0c4f00c000c03030f00c400f1
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 735108897
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400f10c034f00c000c03030cc0c3f00c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cfc0330c3cc000e00cc8f332fccc80033
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 735108937
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf30334332003bc0c03c400c00c0c303030c0d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 735108957
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332003803303c4c0d00c0c30f0300cd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 735109057
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cc0cd0cc800ef0c40f100c0c30f0f0c0d
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 735109137
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3cfcf0f3000c0c300fc0cfc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc00e0c380333334fcd3034f0d0334332
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 735109157
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30c380330cc80cd333400e3037f3c03c4f3000c0c30f0f0f0d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 735908857
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d0f034ccf1003c4c0f10c034fc300ccc0f030000c030300f0c0330c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33033cc003333038030e0c0cc03320003830cdccc3400cd03334c00e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 735909037
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff030f0f3c3cc3f3000c0c30f0c3cf0
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3003830e00ccfcd3c340cd3334332
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 8541028817
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc020038c0e33c4c0d00c303003c7c0d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 14941028817
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0343f103c4cf13fc4f3003c0c3000c3030ccc30f0
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc30e0038c0e3c38c020c08ccdfc340cdf334f02
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 21341028817
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df034cf10fc4ff103c30f000c3030ccc00f1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0e0c38f0e3008f02fc34ccdf33400e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 22621028817
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc020038c0e33c4c0d00c303003c7c0d
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 862628817
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830e30c8ccd3f34f323037ff003c7f3000c3c30f3c0f0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 863429037
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00e0c38c323c34ccd3f34f32
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1181029037
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ff000f033c03c0cf000c0c303cc03f0
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0c2003830e0f34fcd3c340cd3334302
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1181029097
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333ccc330f380330ccc00e3c340c203c403000f033c30340ce
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 8861988817
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0c20038c0e33c4c0d00c033103c7c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21661988817
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0343f130340f100c00f00cc4cf1
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc30e00cc00efc34ccd0308c0e
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1182628877
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d003c4300d0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c33000383f32003c80f0e0ccc8c032330c8cfcd3333433cd0ff34cf32
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1182629037
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00e0c38fcd3c34ccd03c80f130f0f3cf3c0030f0c3f30ffc0c0d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 2463108817
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0038c0e00ccc0df0340f100c303033c40f2
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15263108817
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03330fc00e3f340f20c38f0d03c4c0df3c0030f0c3f30ffc0ccd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 35748817
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83020308c0d00c0c3003c40cd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 99908877
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0020c0803e03c4c0d00c0c3000300cd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 99908897
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f800303c4c0d00c0c3000300cd
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 99909077
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3000f30f1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c03e0c0b3023c0b03e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 227908817
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f8c0d00c0c3003c40cd
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1571908817
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0803e030cc0d00c0c3003c40cd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 4131908817
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c30200f800330340cd00c0c3003c4002
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 14371908817
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0803e030cc0d00c0c3003c40cd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 16931908817
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd300b0f100c0c3003c4c0d
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30c0033c0803ec0fb003
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 739908877
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030330f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc03e0c0b3023c0b03e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 739908897
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0fb0cd30340cd03c403030c0c0cc3c4302
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 739909077
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230340cdc3340f100c0c3030f30f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03ecc08f02fc0b03e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 867908837
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0300ccffc000cc030cf0f3c0c3000c3030f0c0ff0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0334cf1f3c4c0dff300f1f3303cccf330f1
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecc08f02fc08fcdff343cd3337ccdcf34302
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccffe03cf0f33cfbf3ef0f833eccf8cfe
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160
