import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c134M : Machine 4 := unpackMachine4 867908857
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccc0c7ff0f033ccc33c3cf000c0c30f0c0ff0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccdc034c0df0c40f1c3c40cd
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8f02fc0803ef0083023f37fcd300b302
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f333f8ffeccf8f3efcfb033
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 867908877
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cd30340cdff300f1c3c70cd
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccf803ec0f8c3ecc08f02c008c020c0bf02
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3cff8ffefcfb0fe33f8033
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 867908897
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0bc3cdcc00803cd0c33730cd30f34300d3c03000f10c3c000300c0c0f030cc3c000cd
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcc03f330fcfc033cc3f8c033003cfc33e00cf8c33e000f83f02cfc08ff020c0f830fe
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 867908937
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33f0cf333c0c0030c0c3c30ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f33cf8c3e0cf8cfe0c083cd3f340cd3034f0d333403e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 867908957
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f8fcd0c08ccd3c340cd0f34c3e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 867908977
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c0df033cccff33cf03fc3c3000c0c3033c3ff0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff803e30f8fcd33343cd0c0833e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 867909037
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff803e30fbfcd0f34fcd0c0833e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 867909057
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3037c0df0c7cfcfff00f1ffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f3fcf833e3cf8cfe30f830200f8fcdf3343cdff37c3e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 867909077
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7ff0f0f3cfc33c3cf000c0c30f0c0ff0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf8c3ef0f833efc0803e0c0b3023c0b03e
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffefcf8cfef3fb033
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 867909097
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3c0f000f10c03430f0000c030303c0c330f0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0bf00200c0bc3cdcc33403cd30f373002
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf8033e30cf8003ecfc08ff02ffc08303e
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcc03f330fcff033cc3f8c033f00cc00f3
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 867909137
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff03f03fc3c3000c0c3033c3c3c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe30f833e3ff8fcd0c08ccd30340cd0f3403e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 867909157
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0337cfcfff00f133c0ff000c0c30f0c3c3c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f300f8c3e0f34fcd0c0833e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 867909177
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cfcfff00f133c0ff000c0c30f0c3c3c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f300f8c3e33343cd0c0833e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 4771908817
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdc008302c3c4c0d00c0c3003c40cd
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033fc0803ec0f8c33
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 17571908817
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdf008302c3c4c0d00c0c3003c40cd
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033fc0803ec0f8c33
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 5027908817
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f80f330340cd00c0c3003c4302
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 164708817
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f3130c7c310cc7f31
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3e0c0803e30f833e
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1572708817
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30003c003e0300c03030c03400cd000c03030003c40302
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4132708817
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c003030803e0c0c0023c340cd03c403030c0f303034302
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 14372708817
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc003e0300c03030c03400cd000c03030003c40302
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 16932708817
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008f0d03340f100c0c303cc0c0d
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0033c08cc200f8303
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 484708817
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c4f3100c4c31f0c7f31
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340cdf034f0dfc34ccd
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3e0c0803e30f833e
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 804708817
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f3130c7c313cc40f1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c156tll c156tlr
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf3efcfbc3e00f8c3e0cfbfcd0f34fcd3334f0dfc340cdf334302
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 25188708817
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d03340f13fc3ff03037f3033c3c3000c0c303cc3cf0
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f0cf8f3e00ccf0200f8c020f34fcd0c08c3e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 4772708817
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc00830203c4c0d00c0c303cc0f0d
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc3300f803330ccf33
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 17572708817
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f3080cdf00830203c4c0d00c0c303cc0f0d
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3ccff3300ccc33f0cfcf3
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2597348897
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a870000281714a0000a050e280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d130a528000281
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1c7ab6ad40007438ae294a528000), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 3877348897
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d1300000003281
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382438e0000e09a870000382000139e0e0807a80006ce
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1955149644674) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1c7ab6ad421c771ce739c0038000), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1955149644674) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 7717348897
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f2000eba0f7680034543dda0745150f76b9d14543dda073a280f76b9ce8a000000000600f7680001803dda003a2800098000aa8
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d4d01ee000f4d407b81d1d3501eee7474d4000000328101f2e746ba000c8075ae80032e8d6ba0002800050d
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33422121704) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee01d5b580000ebac9e00011aeb27807b80006d600000ae8e0800056ba382000ee8d75940000eb5d6500011ad7594000000a996
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed439ce747bb500001c3eed4000e747bb500739d1c0038eb5bea000e01eb378003ba3acde000e0056fa8003c6b5bea
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33212815062) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940006757) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d6a3ad5d1a8075002ae7440e8b9ce039c00380018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33422121704) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33212815062) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940006757) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 8997348897
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3dda003a28407b8003d350000000ca063d280002816c7a0000a04002800050d294a0000a0407c8003ae8003201d6ba00098000aa800000000600f7680001803dda000d153a528000281
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb5beabb500001c3c003807acde01ee0001b5807b80756d6000e0056fa800056ba3820000002a6580000eb5d65000000575340038075d6500000ae8e080000ebac9e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219212209849) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 9 3 5 0x363d01ef76c4f7680078f4bd294a528000), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219212209849) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 10277348897
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39ce0000e0ba738000382000e01d759407b8003d35000000575340000eb5d650000000ca0407c8003ae8003201d6ba00098000aa800000000600f7680001803dda000d150002800050d
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb5beabb500001c3c003807acde01ee0001b5807b80756d6000e0056fa80000ebac9e3dda003a28800056ba3826c7a0000e0800002ba3820000002a65aed88000eba
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2461955785602) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 9 3 5 0x363d01ef76c4f76c7a7e9ce739c0038000), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2461955785602) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15397348897
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a878000281794a0000a050f280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d130a528000281
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1e7ab6ad4000743caf294a528000), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 16677348897
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d1300000003281
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4000078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e78000027838243ce0000e09a878000382000139e0e0807a80006ce
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2092588598146) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a1e7ab6ad421e779ce739c0038000), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2092588598146) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 20517348897
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f2000eba0f7680034543dda07c5150f76bdf14543dda07be280f76bdef8a000000000600f7680001803dda003e2800098000aa8
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d4d01ee000f4d407b81f1d3501eef7c74d4000000328101f2f7c6ba000c8075ae80032f8d6ba0002800050d
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33422252776) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ee01d5b580000ebac9e00011aeb27807b80006d600000ae8e0800056ba382000ef8d75940000eb5d6500011ad7594000000a996
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed43def7c7bb500001e3eed4000f7c7bb5007bdf1c0038eb5bea000e01eb378003be3acde000e0056fa8003c6b5bea
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33217009366) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940006757) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d6a3ad5f1a8075002af7c40f8bdef03de003c0018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33422252776) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33217009366) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940006757) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 21797348897
noncomputable def c168tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1efd00015ae801eed056b545401eedad6b5454000f900003ae801eed0000345401eed00015454000000000018001eed000001800001300000aa801eed002b5454
noncomputable def c168tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ddb300000af800019ad6b5ae8000f9ad6b5ae801efdad6b5ae8000f9056b5ae8000f9002b5ae801efd002b5ae800019056b5ae801efd056b5ae8
noncomputable def c168tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 107374664424) c168tlll c168tllr
noncomputable def c168tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eedad6af8a101eed0000f8a101eed002af8a101eed056af8a100000000032813ddb3002b5af83ddb3056b5af83ddb3ad6b5af8000050000050d
noncomputable def c168tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eed056b5d4d0000000015d4d01eed00015d4d01eed002b5d4d3ddb1056b5f3d3ddb100000f3d3ddb100015f3d3ddb1002b5f3d3ddb1ad6b5f3d
noncomputable def c168tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060856937781) c168tlrl c168tlrr
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088185799105272) c168tll c168tlr
noncomputable def c168trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ba382000f7002b5d75000f7056b5d75000f7ad6b5d7500000ad6b5d650000700075d650000000eb5d6500007056b5d6500007ad6b5d65
noncomputable def c168trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eed002be9c6000f7056baeb6000f7ad6baeb601eed0001e9c600000ad6bac9e00000ad6ba382000000000a9960000000ebac9e000f7002baeb6
noncomputable def c168trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 493593474) c168trll c168trlr
noncomputable def c168trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7ad6bacde000f7ad6b56d6000070007acde00007056bacde000f7002b56d601eedad6be9c6000f7000006d6000f7000756d6000f7056b56d6
noncomputable def c168trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3dda8ad6b57d73dda8000157d73dda8002b57d73dda8056b57d73dda80000078f0000700eb5bea00007056b5bea00007ad6b5bea3dda8000007d7
noncomputable def c168trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064860138) c168trrl c168trrr
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34003347040710) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34006165577037) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xad6b5056b500eb5002b500075000150000300000), (unpackWindows 4 4 5 0xf701eed0000700000), c168t⟩
theorem c168tlll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlll.values = true := by
  decide +kernel
theorem c168tllr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tllr.values = true := by
  decide +kernel
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 107374664424) c168tlll c168tllr (by decide +kernel) c168tlll_closed c168tllr_closed
theorem c168tlrl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlrl.values = true := by
  decide +kernel
theorem c168tlrr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlrr.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060856937781) c168tlrl c168tlrr (by decide +kernel) c168tlrl_closed c168tlrr_closed
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088185799105272) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trll_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trll.values = true := by
  decide +kernel
theorem c168trlr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trlr.values = true := by
  decide +kernel
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 493593474) c168trll c168trlr (by decide +kernel) c168trll_closed c168trlr_closed
theorem c168trrl_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trrl.values = true := by
  decide +kernel
theorem c168trrr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trrr.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064860138) c168trrl c168trrr (by decide +kernel) c168trrl_closed c168trrr_closed
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 3) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34003347040710) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 3) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34006165577037) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 23077348897
noncomputable def c169tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x72640038280528d9bf66900ef5fb37e780ef60b37e785e64003828052bc0036c746ae40036c744e6c000060000000000600524c0000600003400022200ef4eb37e78
noncomputable def c169tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x6ae60b36cfc52bc0036d0452bdfb36cfc6ae5fb36cfc52be0b36cfc003d9bf66c052bceb36cfc0ef40033aa8528c1c166906ab41c16690003c19d66c06ae4eb36cfc
noncomputable def c169tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7333014890128) c169tlll c169tllr
noncomputable def c169tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1fb32c3d5ea4003404d0014000100d000001128350000eb32c3d5e660b37f0872660b37f085e65fb37f085e64eb37f087264eb37f087265fb37f0800000030a01
noncomputable def c169tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xed5fb33cb50ed60b33cb572a5fb3848d5ea60b3848d72a60b3848d6ae41c148650e9c003546d52bd9bf48656ae59bf486552bc1c148655ea5fb3848d
noncomputable def c169tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7878043975757) c169tlrl c169tlrr
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7345468042500) c169tll c169tlr
noncomputable def c169trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x1ceb36a5a001dfb36a5a72a4000262e0e9c0003646001c0114e520000eb01e1e0001fb01e1e00019960e02001d9bf60f500008940e0200000081a165ea4000262e
noncomputable def c169trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xed59bf72ce0ed41c172ce5ea60a446be72a60a446be0ed419d72ce6ae59c232a65ea5fa446be6ae41a032a6001c1aa7a9e52bc1a032a652bd9c232a672a5fa446be
noncomputable def c169trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8064821850) c169trll c169trlr
noncomputable def c169trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5ea419d5eee72a419d5eee6ae60bb52da0ed5fa45ae60ed60a45ae652bdfbb52da6ae5fbb52da52bcebb52da52bc00b52da6ae400b52da6ae4ebb52da52be0bb52da
noncomputable def c169trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x5ed81c176cf72d81c176cf72d819d76cf5ed99bf76cf72d99bf76cf5ed8000160f72d8000160f72a59bf5eee5ea41c15eee72a41c15eee5ed819d76cf
noncomputable def c169trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6504086200046) c169trrl c169trrr
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7946009302) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7543283957) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 7 0x1c166fe0b37ecceb30674011000c000), (unpackWindows 8 2 7 0x6ae43b552bdca95ea43a7001c000), c169t⟩
theorem c169tlll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlll.values = true := by
  decide +kernel
theorem c169tllr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tllr.values = true := by
  decide +kernel
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7333014890128) c169tlll c169tllr (by decide +kernel) c169tlll_closed c169tllr_closed
theorem c169tlrl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlrl.values = true := by
  decide +kernel
theorem c169tlrr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlrr.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7878043975757) c169tlrl c169tlrr (by decide +kernel) c169tlrl_closed c169tlrr_closed
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7345468042500) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trll.values = true := by
  decide +kernel
theorem c169trlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trlr.values = true := by
  decide +kernel
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8064821850) c169trll c169trlr (by decide +kernel) c169trll_closed c169trlr_closed
theorem c169trrl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trrl.values = true := by
  decide +kernel
theorem c169trrr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trrr.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6504086200046) c169trrl c169trrr (by decide +kernel) c169trrl_closed c169trrr_closed
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7946009302) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7543283957) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 7717348997
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03cfc3f3f0ff3c3f0f03f3c033f0ffcc3fc30fccc3f030000c030300f0c0f0f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0343c0dfff33fcccfcf3000f1ffc33fc0cfcc33f00cfffc0300c0f033f0cc
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0ffc8003e0f3c80f320c3c833f23ff340fcd0ff3433cd3c334fccd3cf340332
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03cfffe0003cfc0f3f3f8ff3e3c3f80f3e0ccf8f33e0fcf8f3fe
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 20517348997
noncomputable def c171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f03cfc0fcf0fc3c00cf00f3c3fcf0
noncomputable def c171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c171tlll c171tllr
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03403f10c037ffccff333f3cc003c7f0ccffc3030ccff030fff0fffc3f00cfcc303ccc
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c171tll c171tlr
noncomputable def c171trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3433cd3cf34fccd0c334f0cd0f33403cd
noncomputable def c171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf833f20ffc830f23ff34033203cc83cf2
noncomputable def c171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c171trll c171trlr
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc033f3ccfcf03f3cff8fffe3f0fcf0fe0fcf8ff3e3ccf8fc3e00cf8333e03cf8fcfe
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c171t⟩
theorem c171tlll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlll.values = true := by
  decide +kernel
theorem c171tllr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tllr.values = true := by
  decide +kernel
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c171tlll c171tllr (by decide +kernel) c171tlll_closed c171tllr_closed
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trll.values = true := by
  decide +kernel
theorem c171trlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trlr.values = true := by
  decide +kernel
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c171trll c171trlr (by decide +kernel) c171trll_closed c171trlr_closed
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 2597349097
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a970000281714a0000a052e280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d330a528000281
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5c7ab6ad480074b8ae294a528000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 3877349097
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d3300000003281
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800070f01ea01cdb380038078bd6000e004eb88000000a896000039e2e7800002783824b8e0000e09a970000382000139e0e0807a80006ce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1955149644674) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5c7ab6ad4a5c771ce739c0038000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1955149644674) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 8997349097
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1900075ae8000f9001d5ae801eed739d54d401eed001d54d401eed039d54d4000f900003ae801efd739ceac001efd001ceac001efd039ceac00001300000aa8000000000018001eed0000018001efd0000eac001eed000034d4
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xeb5d650000703ab5d650000000015d4d01eed739ce825000f700003d350000700075d6501eed001ce825000050000050d01eed0000e8250001973ab5ae8000f9739d5ae80001903ab5ae8000000000328101eed039ce825
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1069507500776) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xf7739d0eb6000f7000006d6000f7001d0eb60000000ebac9e00000756bac9e000f7039d0eb600000ad6ba38200000002ba382000001d6ba382000f7039d5d7500000756b5d65000f7001d5d75000f7739d5d75000000000a996
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3dda9039ce7573dda9739ce7573dda90000e75700007756b5bea3dda90000070f3dda9001ce7570000773abacde0000700015bea000070007acde000f703ab56d6000f773ab56d60000703abacde0000700eb5bea
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060857403094) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32005381477) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x756b573ab503ab500eb5739d5039d5001d50007500015739ce039ce001ce0000e0000300000), (unpackWindows 4 4 5 0xf701eed0000700000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1069507500776) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 3) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 3) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060857403094) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 3) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32005381477) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 10277349097
noncomputable def c175tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed8feb5fb8bb6201d7ee2ed88eb5fb8bb635ad7ee2ed88000fb800000000600f76800018000260002aa2ed88003fb8
noncomputable def c175tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb63faffee2ed88ebffb8bb635affee2ed8801ffb8bb623fd7ee2ed8d7f5fb8bb63ffd7ee2ed8807ffb8
noncomputable def c175tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219216359352) c175tllll c175tlllr
noncomputable def c175tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7683f54d43dda3ad5350f76d6b54d43ddbfad5350f7680034d4bb623fffee2ed8d7fffb8bb63ffffee0f7680754d4
noncomputable def c175tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dda0ffd350f76d6bf4d43ddbfafd350f76807f4d43ddb5fd5350f76fff54d43dda007d350f768ebf4d4
noncomputable def c175tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062618485972) c175tllrl c175tllrr
noncomputable def c175tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219216400312) c175tlll c175tllr
noncomputable def c175tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8ff5ae800335ad6ba000cfeb5ae801f20fd6ba000c8075ae83ddb5ffd350f76ffff4d401f2000eba000c8eb5ae8
noncomputable def c175tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dfa3ffeba0f7efebfae83dfa0ffeba0f7e8ebfae801f3ffd6ba0f7e801fae83dfa01feba0f7ed6bfae8
noncomputable def c175tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33512446696) c175tlrll c175tlrlr
noncomputable def c175tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf76febfd453dda01ff514f768ebfd453ddb5aff51407b8003d353dfbfffeba00000003281000a0001434f76801fd45
noncomputable def c175tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xffad75940000eb5d6500015ad75940000015d4d3dda3fff514f76d7ffd453ddbffff5140038075d65
noncomputable def c175tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062605946181) c175tlrrl c175tlrrr
noncomputable def c175tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064841509608) c175tlrl c175tlrr
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062618526932) c175tll c175tlr
noncomputable def c175trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf76800e8a60000002a6580000ebac9e00015aeb27800002ba38201ee3fd75d407bd7f5d7501efffd75d400056ba382
noncomputable def c175trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ee0febad8f76d7ee8a63ddbffba298f7683ee8a63dda3aba298f76d6ae8a63ddbfaba298f768fee8a6
noncomputable def c175trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062602205350) c175trlll c175trllr
noncomputable def c175trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8ff56d601ef5ad5b5807bfeb56d601ee0fd5b5807b80756d601ef5febad807bfffaeb601ee0001b5807b8eb56d6
noncomputable def c175trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb520001c3c003d6b5bea000ffad6fa80038015bea01efffd5b58003807acde000ffaeb3780038eb5bea
noncomputable def c175trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33244010198) c175trlrl c175trlrr
noncomputable def c175trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33168535222) c175trll c175trlr
noncomputable def c175trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed4801f757bb523fd5d5eed4d7f5757bb53ffd5d5eed4feb5757bb5201d5d5eed48eb5757bb535ad5d5eed483f5757
noncomputable def c175trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb520001dfeed4d7ff757bb53fffdd5eed483ff757bb523afdd5eed4d6bf757bb53fafdd5eed48fff757
noncomputable def c175trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138986327) c175trrll c175trrlr
noncomputable def c175trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb53ffd5dfeed48ff577fbb535fd5dfeed4feb577fbb5201d5dfeed48eb577fbb535ad5dfeed483f577f
noncomputable def c175trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb53fffddfeed48fff77fbb535ffddfeed4febf77fbb5201fddfeed48ebf77fbb535afddfeed483ff77f
noncomputable def c175trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138593151) c175trrrl c175trrrr
noncomputable def c175trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138478463) c175trrl c175trrr
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218138478423) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33155931509) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xffff5ffc7ff83fffd7f5afc75f807f003fffd6bfa8ff507ebfad6b5a8eb500ea00540018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c175t⟩
theorem c175tllll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllll.values = true := by
  decide +kernel
theorem c175tlllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlllr.values = true := by
  decide +kernel
theorem c175tlll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219216359352) c175tllll c175tlllr (by decide +kernel) c175tllll_closed c175tlllr_closed
theorem c175tllrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllrl.values = true := by
  decide +kernel
theorem c175tllrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllrr.values = true := by
  decide +kernel
theorem c175tllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062618485972) c175tllrl c175tllrr (by decide +kernel) c175tllrl_closed c175tllrr_closed
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219216400312) c175tlll c175tllr (by decide +kernel) c175tlll_closed c175tllr_closed
theorem c175tlrll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrll.values = true := by
  decide +kernel
theorem c175tlrlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrlr.values = true := by
  decide +kernel
theorem c175tlrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33512446696) c175tlrll c175tlrlr (by decide +kernel) c175tlrll_closed c175tlrlr_closed
theorem c175tlrrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrrl.values = true := by
  decide +kernel
theorem c175tlrrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrrr.values = true := by
  decide +kernel
theorem c175tlrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062605946181) c175tlrrl c175tlrrr (by decide +kernel) c175tlrrl_closed c175tlrrr_closed
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064841509608) c175tlrl c175tlrr (by decide +kernel) c175tlrl_closed c175tlrr_closed
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062618526932) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trlll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlll.values = true := by
  decide +kernel
theorem c175trllr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trllr.values = true := by
  decide +kernel
theorem c175trll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062602205350) c175trlll c175trllr (by decide +kernel) c175trlll_closed c175trllr_closed
theorem c175trlrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlrl.values = true := by
  decide +kernel
theorem c175trlrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlrr.values = true := by
  decide +kernel
theorem c175trlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33244010198) c175trlrl c175trlrr (by decide +kernel) c175trlrl_closed c175trlrr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33168535222) c175trll c175trlr (by decide +kernel) c175trll_closed c175trlr_closed
theorem c175trrll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrll.values = true := by
  decide +kernel
theorem c175trrlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrlr.values = true := by
  decide +kernel
theorem c175trrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138986327) c175trrll c175trrlr (by decide +kernel) c175trrll_closed c175trrlr_closed
theorem c175trrrl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrrl.values = true := by
  decide +kernel
theorem c175trrrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrrr.values = true := by
  decide +kernel
theorem c175trrr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138593151) c175trrrl c175trrrr (by decide +kernel) c175trrrl_closed c175trrrr_closed
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138478463) c175trrl c175trrr (by decide +kernel) c175trrl_closed c175trrr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138478423) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33155931509) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c176M : Machine 4 := unpackMachine4 14117349097
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6ebc1a14a6072a4003424876a400342486ab41a14a604e6c0000600000000006006e2c0000600822c000060000340002220
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76a61a5868872a50a5868876a50a5868872a61a586880ef61a57e786ebd2c34a606ae40036e740ef50a57e786eec0038284
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7332897704544) c176tlll c176tllr
noncomputable def c176tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x72dc003242d6eee1a56f0c00000030a010014000100d6ae61a56efc003c19d66c0003d2bf66c06ae50a56efc6eed0a56f0c
noncomputable def c176tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x6ae52c330a56ae41a130a56eec1a130a50001fb32c3d7704003242d000001128350000eb32c3d0e9c003546d
noncomputable def c176tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8167954261037) c176tlrl c176tlrr
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1027571137192) c176tll c176tlr
noncomputable def c176trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8940e0276de1a544bd001c19d60f5001d2bf60f576dd0a544bd0ed50a53cb50ed61a53cb572dd0a544bd72de1a544bd
noncomputable def c176trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xed419d72ce001ceb36a5a001dfb36a5a001c1aa7a9e0e9c000364600000081a160000eb01e1e0001fb01e1e001c0114e52
noncomputable def c176trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 429264386) c176trll c176trlr
noncomputable def c176trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76dd0985eee0ed50985ae60ed61985ae672dd0985eee6ae52a252de001d29e7ad66ae419252de6eec19252de6eed2a252de
noncomputable def c176trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x76dd2c3769776dc1a1769772dd2c376977704000160f76de1985eee6eec192530672dc000160f72dc1a17697
noncomputable def c176trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7893639782126) c176trrl c176trrr
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1019295527630) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7622807990437) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x12c34afdfb33ace1a542941a10674011000c000), (unpackWindows 9 2 7 0x1dc16eedab976ddcb70ed43a7001c000), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7332897704544) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlrl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlrl.values = true := by
  decide +kernel
theorem c176tlrr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlrr.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8167954261037) c176tlrl c176tlrr (by decide +kernel) c176tlrl_closed c176tlrr_closed
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1027571137192) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trll.values = true := by
  decide +kernel
theorem c176trlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trlr.values = true := by
  decide +kernel
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 429264386) c176trll c176trlr (by decide +kernel) c176trll_closed c176trlr_closed
theorem c176trrl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trrl.values = true := by
  decide +kernel
theorem c176trrr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trrr.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7893639782126) c176trrl c176trrr (by decide +kernel) c176trrl_closed c176trrr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1019295527630) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7622807990437) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 15397349097
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050d01ea000f0d5a978000281794a0000a052f280002810000000ca0407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d330a528000281
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e780000278382000e01cf1740000e73c5d000139e0e0807a80006ce
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80965) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5e7ab6ad480074bcaf294a528000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80965) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16677349097
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73c5d39ce0000e080000013c45000a000143407a8003c35000e01cf17407b80039e0002e01ce78000880009a800000000600f5680001803d5a000d3300000003281
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe39ceb8aad4800078f01ea01cdb380038078bd6000e004eb88000000a896000039e2e7800002783824bce0000e09a978000382000139e0e0807a80006ce
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2092588598146) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e6004c0018000), (unpackWindows 9 3 5 0xf56a5e7ab6ad4a5e779ce739c0038000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2092588598146) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 20517349097
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15d4d000e01d7594002800050d003201d6ba0000000328101ee000f4d4f76801d8c43dda000d350f76800f8a400000000600f76800018000260002aa007c8003ae8
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb620003afeed88000ef7000e0056fa80038eb5beabb520001e3c07b80006d601ee01d5b58000000a99600000ae8e0800056ba38200003aeb278003807acde
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15424869) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00540018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15424869) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c181M : Machine 4 := unpackMachine4 7717349197
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0fcfc03ff00cfc0fcf0ff3c0f3f03c3c033300fcc3f030000c0303000cc3f0f0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc343f0d033c7fffc003c4300dff3f3ff3cfc3f3f33cfc0f0333c0fcf3f3fc
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03e0ffc8003e0f3c80f320c3c833f23ff340fcd0ff3433cd3c3340ccd3cf340332
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf0333cfffe3c33cfccf3f3f8ff3e3c3f80f3e0ccf8f33e0fcf8f3fe
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20517349197
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc03fc03ff0fc0f0f0f0000c03030fc0c033f0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334300d0033400f1fcff03ffcffff00ff1
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e0cfc83ff2000f80f3203f343fcd00cc830f2
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff03ffcfffe03cf8f0fe3cff8f0ff
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 101508877
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccffc300c3030cf0f3c0c3000c3030f0c0ff0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03370cd3337cf130370f13f300f133c7c0d
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efcc803ec0f8332ccc80323f37fcdc0c8f32
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3300ccc3f30f0fe0ffbf3eccf8f3e03fb3fe
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 101508897
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c30c0330f1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c003330c03eccc8f32fccb03e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 101509077
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcffc303cf0f0cf0f3c0c3000c3030f0c0ff0
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03370cd3337cf130370f1fff00f133c7c0d
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efcc803ec0f8332ccc8c323f37fcdf0c8f32
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f00ccc3f30fcfe3ffbf3eccf8f3e33fbffe
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 229508817
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c0f8cc3fccb3323cc803ec334c0d03340f100c0c30c3c4332
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1573508817
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30c03e3ccbf32c0f833203370cdc3c403030c00f13037332
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 4133508817
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb0cd00c8332c3c4c0d00c0c3003c40cd
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f300ccc3f30c003fcc803ec0fb003
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 14373508817
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30c03e3ccbf32c0f833203370cdc3c403030c00f13037332
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 16933508817
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb0cd30c8332c3c4c0d00c0c3003c40cd
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff00ccc3f30c003fcc803ec0fb003
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 4453508817
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cb0320cc8c0d03340f100c0c30c3c70cd
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3cf0fc03cc0f0c3ccc3f30f03ec3c803e300c00f
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 17253508817
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc33f330c03ef00cc3f0cc80cdf0c80f100c0c303034cf2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 741508877
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccdc3c4c0d3f33fcc03c40cd
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf3200fb03e0ccb3323f37fcdc0c8f32
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 741508897
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c30f0330f1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc03eccc8f32fccb03e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 741509077
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbf3ef3fbc330cf803ef0fbc323f37fcd0cc8f3e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 869508837
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0300ccffc000cc030cf0f3c0c3000c3030f0c0ff0
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0334cf1f3c4c0dff300f1f3303cccf330f1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03eccc8f32fcc8fcdff343cd3337ccdcf34332
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfffe33cfcf33cfbf3ef0f833eccfbcfe
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 869508857
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccc0c7ff0f033ccc33c3cf000c0c30f0c0ff0
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccdc034c0df0c40f1c3c40cd
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ef0f8f32fcc803ef0c83323f37fcd30cb332
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f3fbffeccf8f3efcfbc33
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 869508877
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cd30340cdff300f1c3c70cd
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccf803ec0fbc3eccc8f32c0cbc320ccbf32
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3cffbffefcfb0fef3f8c33
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 869508937
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c0030c0cf033f0c
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fcdff37ccd3c340cd33343cd
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 869508957
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037fccf033f0cf3300f1
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbfcd0cc83cd0334ccdf334fcd
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 869508977
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd03c7cccff30c0dffc3cf03fc3c3000c0c3033c3c0c
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0f803e30fbfcd0f34fcd0cc833e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 869509037
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff803ef0fbfcd0f34fcd0cc833e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 869509057
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3037c0df0c7cfcfff00f1ffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3fcf833e3cfbcfe30f833200f8fcdf3343cdff37c3e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 869509077
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbf3ef3fbc330cf803ef0fbc323f37fcd0cc8f3e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 869509137
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c43fc33f3cfc3ff3ff00fc0ff033c003030c3c30f3c3c3c
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cff3e0cf8f3ef3f803eff343320f340cd3337ccd3f37c3e
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 869509157
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff803ef0fbfcd0f34fcd0cc833e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 869509177
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd03c7cfcfff0c0dffc3cf03fc3c3000c0c3033c3c3c
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ff8cfef3fbffe3cfbc3e0cf83323f37fcd00fbf3e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 4773508817
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cdc0cb0f100c0c3003c4c0d
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cf03e3ccbf3200f8c33
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 17573508817
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc33200fbc3330340cd00c0c3003c7c32
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1061508877
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30340cd3f300f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3f8c333cc803ec0c8332cccb03e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1061509077
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340f1f3f03fcfff0c0d
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c211tll c211tlr
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333ccffe33fbcfefff8f3ef0f833e0cc8fcdff37c3200fbf3e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1189508877
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c0d03370cdf3300f100c0c3033330f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0f83fe3ccbf3200fb3fe
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1189509077
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340f1f3f0ffcfff0c0d
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c213tll c213tlr
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333cc3fe33fbcfefff8f3ef0f833e0cc8fcdff37c3200fbf3e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 102308857
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1fcc40f133c433100c4c31f0c4f31
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccdf034f0d3fc7ff13037f0d
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf8f3efcf8c3eff3433200fbc3e
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 102308877
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c03c300cc800f2000f800f10c034030c000c030300033000cd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 102308897
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc300cc8003e0000c00f10c034000c000c0303000c3000cd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 102308957
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c310c3003130c4f31
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e0cc803e30f833e
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 102309037
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30cc803e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 102309057
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f310cf0c31f0c7f31
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e0cc803e30f833e
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 230308817
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e3034ff003c4f3000c0c3033c0f0d
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1574308817
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130343f03fc00f13cc00f000c0c300cc0cf0
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33e030c00f3f343320334ccd0f3403e
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 4134308817
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c00cf000f80cc300f0c00cd00cc800f1000c030300c03400f2
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 14374308817
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0cc80cd0f3403e3034ff003c4f3000c0c3033c0f0d
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 486308817
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c0d03c7ff00cc4cf1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c330f833200f833e3f37ccd0f340cd3c37f0d3337fcd
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 742308837
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fcc3c3000c303030c3330
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4f0c03c7ff0f3c33f03fc0c0c
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c225tll c225tlr
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf803eff3433230f83cd3337ccdfc34c0df034f0d0334fcd
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 742309037
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33200f833e33343cd3034f0d0334fcd
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 742309057
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f3130f0f3cf0c40f1
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c227tll c227tlr
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e00f8c3e0cfbfcd0f34fcd3334f0dfc340cdf334332
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 870308817
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e3f343320334ccd0f3403e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2214308817
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fcc3c3000c303030c3330
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf13fc7ff0f3c33f03fc00f1
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3312) c229tll c229tlr
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c33e00f8c3e3cfbfcd0f34fcd3334f0dfc340cdf334332
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3312) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 15014308817
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33e03ccc3f3f343320334ccd0f3403e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 426308817
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f303030c03e0c08f02c00c0cd3034f0d3cc003030c033003c4c02
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 8298308817
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0200c00f1303403e
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 14698308817
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080cd300830203c4c0d00c0c303cc0f0d
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c0c3c30c303000f003300f303
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 21098308817
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f08f023308c020f34fcd0c08f0d0fc4c0d3fc003003c0cf003c4ccd
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc03f0f0f3c3c0fc0c3cc0cf03300c33e000f0030c0f0c3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 746308837
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdf3c4c0df0340f1c3c4c3000c30303030cf1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f330fbc3ec0cff0200fb302f0083023c0b03e
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 746308857
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4c0dc0c4c3100c0c303033c31
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03ec0cc0f33c0bf023008302cc0803e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 746308877
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230340cdc3340f100c0c3030330f1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc03e0c0b3023c0b03e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 746308897
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030330f1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 746308937
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0c033300c003c4000c000c03030cc0c0c00c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ccc033003cc330230334300200c08003e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 746308957
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000b00d30340cd03c70f100c0c30303000d
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0803e3008302cc0b03e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 746308977
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030330f1
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 746309057
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d0337c3100c0c3030f00f1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303cff020c0b3023c0803e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 746309077
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230340cdc3340f100c0c3030f30f1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303cff020c0b3023c0803e
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 746309157
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030f30f1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 746309177
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080cdc334c0203c70f100c0c3030f0c0d
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fec0cc0f3c0f8c3e3c0bf0200f80fe
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8938308817
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33c08f0d30080f100c0330303403e
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21738308817
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300830233343cd3f340f10fc43f000c0cf03fc0c0d
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3c0ff0ffc0cc0f33f0803e0cf8cf3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 746628897
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400c03c4cf000c0c303cc0ff0
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc03e00cc30203343cd3008f02
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 746629097
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f3c03c4c0df0f033c00c3c3000f0f3c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e330bcc200fbf3e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14379108817
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f000f80c0300c0c00cd0c00800f1000c030300c0340302
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 107428897
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323034ccdf3340f100c3c30f0330f1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cf3efcf833ef3c803ec0fb33e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 171428897
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c4c0d00c4c3100c3c30f033c31
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f33e3cfbf3e00fb03e30c8cf2f3c833e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 299428897
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323034ccdf3340f100c3c30f0330f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033cfbf3e000c33ef3c803ec0fb33e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 427428897
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ef000c30320c3c8003e003c4300d000c0f0303c03030cd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 491428897
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f13034c3100c3c30f033c31
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cf3efcf803e30c8cf2f3c833e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 555428897
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cf3efcf803e33cbcf20cf8c323337ccd03c4030f0c3c0c3037c32
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 811428897
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c30f0300f1
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcfb03e33cbcf200f833e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 875428897
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323034ccdf3340f100c3c30f0330f1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf3efcf833ef3c803ec0fb33e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 939428897
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf334c3203c70f100c3c30f030c0d
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcfb03330cf33e00fb03e0cf8f3e
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1131428897
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334c0df034ccd03c4cf100c3c30f033cf1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc33e3cfbf3e00f8c3ef0c8cf2f3cbc3e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1195428897
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333cfbf3e00f8cf2f3c833ef334c0d3337c0c00c3c3003c4c32
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 107429097
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf13037c0df0f00f100c3030f0c0cf1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33e3cfbf3e00f8c3ef0c8cf2f3cbc3e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 171429097
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c4c0dc0c4c3100c3c30f0f3c31
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f33e3cfbf3e00fb03e30c8cf2f3c833e
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 299429097
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf334c3203c70f100c3c30f0f0c0d
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03fcf8003c00f33e00fb03e0cf8f3e
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 427429097
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cf3efcf803e33cbcf20cfbccd3034ccdf0f0030f0c0c3c03c4c32
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 491429097
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034ccdf3340f100c3c30f0f0c0d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cf8f3efcf8c3e33cbcf200fbc3e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 555429097
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30f0f0c0d
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcfbc3ef3c803e30f833e
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 747429097
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3e00f8cf2f3c833ef334c0d3337c3c00c3c3003c4c32
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 811429097
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3efcf803e33cbcf20cfbccd3034ccdf0c4030f0c3c3c03c4c32
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 875429097
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3efcf803e33cbcf20cf8c323337ccd03c4030f0c3c3c3037c32
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 939429097
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3e00f8cf2f3c833ef334c0d3337c3c00c3c3003c4c32
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1131429097
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333cfbf3e00f8cf2f3c833ef334c0d3337c3c00c3c3003c4c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1195429097
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30f0f0c0d
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcf8cfef3f833ef3c803ef0f8f3e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 427908897
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0334f0c03c4c0d3cc0c0c00c0c300cc030c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff03030f0c3c00fc030cc8f3200fb303
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 427908937
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3200f80f100c000c3030c0d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 427909157
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330c03e0cc8f32f00c0cd3034f0d3cf003030f033c03c4c32
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 427909177
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f8c3ef0f8cfef0c8c0d30cbc3c00c0c3c03c403e
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 14699908817
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcf3e00f833efcf8cf2f334c323034030f0c00f13337cf2
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2027908817
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c8c0df034ccd03c4cf100c3030f0c3cf1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf3efcfbc3330fbc3e33cbcf200f833e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 3307908817
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c30c0c40f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf3efcfbc33c0f833e33cbcf200fb33e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 4587908817
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccdc0c8c32c3c4c0d00c3c3003c4ccd
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffcf8c33f0cf33e00fb03e0cf8f3e
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 9707908817
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c8c0d00c3c3003c7c0d
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3ef0cfc3ef3c803e30f833e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 10987908817
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334c32f0c8c0d00c3c3003c4ccd
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff3ef0cc33e00f8c3ef0f8f3e
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 14827908817
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcfbc330cfbcf200f8f3e30c8ccdf3340f100c3c303034cf2
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 16107908817
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fff3ef0cc33ef3c803e3cf8c323337ccd03c4030f0c3c313034cf2
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 17387908817
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fff3ef0cc33ef3c803e3cfbc32f334c323034030f0c00f13334cf2
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 18667908817
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcfbc330cfbcf200f8f3e30c8ccdf3340f100c3c303034cf2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 22507908817
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcfbc330cfbcf200f8f3e30c8ccdf3340f100c3c303034cf2
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 23787908817
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334c32f0c8c0d00c3c3003c4ccd
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfef0ccf3e00fbc3e0cfbf3e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1067908937
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf3200fbf333c340f13034ccc00c030c3f30c32
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1067908957
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43fcc3ff3003310333033cc000c030cc3c330f3cc
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80f0d0fc34ff0d00c34330d0f3c4300d3c034f30d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc303e030f83c3e0fcc8ff32030c833323ccc8003e
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccf3f3fcfccfff3fc3ccfcf30cccc3f333c3cffcf3
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1067909177
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fef0c8c0d30cbcfc00c0cfc03c403e
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2411908817
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccd33c7cf100c303003c4c0d
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf3efcfbc3330fbc3e33cbcf200f833e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 15211908817
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffcfbc330cfbcf200f8f3e30c8ccdf3340f100c3c303034cf2
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 172228997
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330c803e03c40300330c0d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 9388708817
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c4cf100c03300cc4c0d
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f80c3033ff3230cbc323cc803e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 10028708817
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343f13fc40f100c03f00cc4cf1
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff34ccd0c34f0dfc37ccd
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c297tll c297tlr
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c0f30cf8f3e033c03e3fcbff233cbc323ccbf32f3c8c3e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 14124709037
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f13034ccdf0f0cfc00c3c3030f3cfc
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff0cf8f3e33cbcf200fbf3e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 18668708817
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cf8c3233cbcf23034ccd00c3c3003c7ccd
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffcfbc3330fccff
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 237828817
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cf03c308302cc0803e0334c0d3c34f3000c0c3003c7002
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1518628817
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c430f1cc3c4f0f0000c0c030cc0c3f0f0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc8c032f00cb33cd30337c0cd0cf34f3cd
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8cf3ef3cfb303e3ccc8003e0c0f80f3e
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03f33c33cf0cf003303fbc0fe0c00c33c3
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2798628817
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7ff0c0c4c3133c3cf000c0c30f0c0ff0
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc334ccdc034c0d0337ccd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf803ec0f833eccc8f3230cbc320ccbf32
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ffc3303cccf330fcc3c3fb3fe300cfc3
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 4078628817
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032cf34fcdc334c0d03343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3f0cc03330cc0fc3f833eccf803eccc8f32c0fb3fe
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 5358628817
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8fcdc3343cdcf34032
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3000f003300f0fec0f833eccfb3fe
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 9198628817
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032300c830320cf3430cdcc33733cd0c03400f130034f030000c330303c3c0c0cd
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f0cf0f33c30c30c3003cc00f30c333cf8c33e03cf8c03ecccc8003e00cf8c0fe
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10478628817
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032cf34fcdc334c0d03343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3f0cc03330cc0fc3f833eccf803eccc8f32c0fb3fe
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11758628817
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03c33c33003cc0fe000f80f3e0c00cc0323033433cd003c40030cc0c0f0f00c0343332
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 14318628817
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332ccf3730cd0cf34c0323033400f10c034f030000c330303c3c030cd
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c3cc0ff30c3cc00c30c30cf0ccf3e303f8c33e300f8033e03cf83003
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 15598628817
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbfcdc0c83320f373cd03370cdf334fcd
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fb33e3cfbf3e30fbc3efcc803ec0f833e
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff0cc3f33ffcc3300fc03330cfc3
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16878628817
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb032f0c8332cf34fcd3337ccd0f37fcd
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fefffbf3ec3fbcfe0cfb33e00fb03ef0f8f3e
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3f0ffc3f00ccc3f30cc3f
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 18158628817
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4c0df3c0ff000c0c3033c3ff0
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbfcd0f373cd3f37032
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3fb3fe300cf3ec0f833eccfbf3e
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ff30cfc3ff0fc3f
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 21998628817
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032cf34fcdc334c0d03343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3f0cc03330cc3fc3f833eccf803eccc8f32c0fb3fe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 23278628817
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8fcdc0c83cd03370cdcf370f1ffc00f1f3c003030c0cf03fc0c0d
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff330f3fe300cfc3c3fb33e03fb03e3cc803e0cf83fe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 24558628817
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0ccb3323cc8fcdc3343cdcf37032
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cff8c03330f0fe0cfb33e03f83fe
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff3f0cc3f03fccff
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 1519428817
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000103400000032810001438ca040068007cb800000000601cb9000018000019a1c601cb68007cb8
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b5c0000e0aee58003dc9035c0000e0aee580f9a35000b9a1d03400000f9a358b9603e68d62e58003dc9
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975013868557) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b960021bb9d1700075e675dc001d799d171f34bae00000021a5800050e8696035c7cd2279d771f34bae
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbbae03e5d4dae880f97538bae03e5d4dcb680007238b96000247eee5800091f001a0001c8c006e687723
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222701901550) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32719746) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e699a1c0038000), (unpackWindows 11 3 5 0x1775e2ebb5d175dce8b80d7396d001b772e2e58000), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975013868557) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222701901550) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32719746) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 2799428817
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040d000b7a1d035cb900002810000000ca0400050e3281294a0000a064528000281000000006000005e87180001a001eee17228000281
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba203ddd4e2e5800091f001a0001c8c006de87723000143a1a580d71ef489e035c0000e080001ef438200000021a59d1700075de
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014325) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de97a1c0038000), (unpackWindows 10 3 5 0x1cb935d1745c06b8006c5cb5c8b2294a528000), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014325) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15599428817
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040d000b7a1d035cb980002810000000ca0400050e3281294a0000a066528000281000000006000005e87180001a001eee17328000281
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba203ddd4e2e5800099f001a0001c8c006de87723000143a1a580d71ef489e035c0000e080001ef438200000021a59d1700075de
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014325) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de97a1c0038000), (unpackWindows 10 3 5 0x1cb9b5d1745c06b8006c5cb5ccb3294a528000), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014325) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c318M : Machine 4 := unpackMachine4 18159428817
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e00000e080001f76382cc1a03ef95400000fbb3d9c1a03ef955b540000382000a000143400000032810001638ca060da8007da0000000006000006ec7180001e001f700002eec750d
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9c3203ee1cf30c80fb873001fbb1e0af3068000a9f001e00020adf0980fb85b836a000100e13800076ee8660001dbba1381f7ccb6000163a9e580f81f7699e86607df32da7068000a9f
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42902) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eedbb1c0038000), (unpackWindows 11 3 5 0x1986670cc1b57c270cc213801f0001f98367068000), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42902) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 23279428817
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f3438200000021a58002e68740d000003e68d40d700003820000000ca0400050e3281000000006000006687180001a001f2e0002800040d
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8bae00037bc006e6877238bae000373dae880f9753745c001d79a2e5800099f035c7cd2279d170013bae745c006ef780068000723
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84838038) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e699a1c0038000), (unpackWindows 5 3 5 0x35d1745c06b80068000), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84838038) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 24559428817
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x50e8696035c7cd22780001f34382000003e68d40d7000038200000021a5800050e3281000a00010340068007cb80000000060000066871800000000ca04002e68740d
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7474007efde3ae8000fff8eba0003f3dae880f97536ba20fdf5ac006e687723745c004eebe2e5800099f7474007fb79d1700075e6001a0001c8dae88277d3b
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000649535198) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7c07c9f3400279a1c0038000), (unpackWindows 6 3 5 0x1d1d35d1745c06b80068000), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000649535198) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 429349037
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e03c4c0d00c0c3000f00cd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 429509077
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4c0d3c34f3000c0c300cc003c
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3cc0cf03030f0030c08f0200f8c03
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 430629077
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f3c03c4c0df0f033c00c3c3000f0f3c
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc300f833ef0c8cf2f3c8f3e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 495908817
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03030cc3e00c803e300c00d30340f100c033133c7c0d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 14701348817
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f8c0330340cd00c0c3003c4302
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 748868837
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cf13037c0df0300f100c3030f0c0cf1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e00f8c3ef0fbf3e
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 748868857
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c4c0dc0c4c3100c3c30f033c31
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 749028877
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023034ccdf3340f100c3c30f0330f1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec0f833eccfbf3e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 749188877
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c4c0d00c4c3100c3c30f033c31
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33ec00803ec0f8f3e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 749348877
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x23034ccdf3340f100c3c30f0330f1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 749508877
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00830233340cdc337ccdc3c7c0c03c7c3000c0c303030c0d
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc03330cf0f33cf833eccf803e3c0bf02c0fbf3e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 749828877
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3cfc002000f8033e003c4300d000c0f0303c03030cd
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 749988877
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f13034c3100c3c30f033c31
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec00803e0cfbf3e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 750148877
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bccdc008c0203c4c0d00c3c30f030ccd
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 750308877
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cf0023337ccd03c4030f0c3c0c303403e
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 750628877
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf332fcf37c032cc337c0cd0c334f3cd003c4f00cfc330f030000c33030fc3c0300d
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30c3cc3033cc0cf30f33fcf83f3ecfcf8033e000fbc03ef0cfbff3e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 750788877
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c30f0300f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 750948877
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf33703203c70f100c3c30f030c0d
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 751108877
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323034ccdf3340f100c3c30f0330f1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec0f833eccfbf3e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 751428877
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf37c0320c33730cd0cf34f0cc003c4f0f0000c0f0303c030300d
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcf30330c3cf30f303cfbcf3ef00f8033ef0cf83033
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 751588877
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334c0df034ccd03c4cf100c3c30f033cf1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e00f8c3ef0fbf3e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 751908877
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3ef334c0d3337c0c00c3c3003c7032
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 749028897
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd30340cd3fc43f1cfc7ff103c70f0f033c3000c0c3003c30f1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf3fcfb33e3cfb033c0fbf0200fb302f3343023c0833e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 749188897
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33430203370cd33340f1c3c7c3000c0c30f030c0d
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccf803e3c0bf02c0f8f3e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 749348897
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc08ccd03370cdf3340f1c3c7c3000c0c30f030c0d
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cf0333cfbf3e30cf03e0cfb0c2fc080c200fb33e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 749508897
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b30233340cdc337ccdc3c7c0c03c7c3000c0c303030c0d
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0ccc33c3cf33e3cfb03efc0803e0cfbf3e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 749988897
noncomputable def c347tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158d9969b08a2201da6c015880769b08a23665a6c2288800040c00000000602283800018003e20000600158800040c
noncomputable def c347tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06288da7644c056369d9132288d99644c056369da6c2288807644c056201d9130158d99644c
noncomputable def c347tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373198506416) c347tlll c347tllr
noncomputable def c347tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab2ccb45002a3b32d1511432ccb45ac50cb32d151140eccb454450000ec76b140003b1d001e000ed16b140eccb45
noncomputable def c347tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2acb4ed1511432d3b45ac50cb4ed16b140ed3b45ac513b32d1400aceccb4544503b4ed1400a8ed3b45
noncomputable def c347tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173682441029) c347tlrl c347tlrr
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c347tll c347tlr
noncomputable def c347trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158da766228a236659888158d9966228a2369d988a2888076622ac513b4ed1400aced3b4500000029e581588076622
noncomputable def c347trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a000e36d11400038dbac50000e36eb1400003830001665ab580005a76ad644500000e0c00780008ab
noncomputable def c347trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 486078) c347trll c347trlr
noncomputable def c347trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3b3236d1144ecc8dbac513b3236eb1432cc8dbac503b3236c00a8ecc8db4450cb3236c00ab2cc8db
noncomputable def c347trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3b4e36d1144ed38dbac513b4e36eb1432d38dbac503b4e36c00a8ed38db4450cb4e36c00ab2d38db
noncomputable def c347trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173615360219) c347trrl c347trrr
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173615331547) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173682469701) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 7 3 5 0x54158c511001f58a11140000), c347t⟩
theorem c347tlll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlll.values = true := by
  decide +kernel
theorem c347tllr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tllr.values = true := by
  decide +kernel
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373198506416) c347tlll c347tllr (by decide +kernel) c347tlll_closed c347tllr_closed
theorem c347tlrl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlrl.values = true := by
  decide +kernel
theorem c347tlrr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlrr.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173682441029) c347tlrl c347tlrr (by decide +kernel) c347tlrl_closed c347tlrr_closed
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trll.values = true := by
  decide +kernel
theorem c347trlr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trlr.values = true := by
  decide +kernel
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 486078) c347trll c347trlr (by decide +kernel) c347trll_closed c347trlr_closed
theorem c347trrl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trrl.values = true := by
  decide +kernel
theorem c347trrr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trrr.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173615360219) c347trrl c347trrr (by decide +kernel) c347trrl_closed c347trrr_closed
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173615331547) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173682469701) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 750788897
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323337ccd0334c0df0370cd33c40f1c3c7c3000c0c30f033cf1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3c0ccf3efcf8c330cf8c3ef0f803e3ccbf32c0fb33e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 750948897
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f3370cd333433230340f1c3c7c3000c0c30f0300cd
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cff3ec0cfc33ccfbc3e0cf803e33cbcf2c0f8f3e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 751108897
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33433203370cd33340f1c3c7c3000c0c30f030c0d
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccf803e3ccbf32c0f8f3e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 751588897
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158d9b69348ca201da4d015880769348ca366da4d2328800040c00000000602283800018003e20000600158800040c
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1936cdb45ac643b36d1400a8ecdb459464db36d140078003b45000a00014365140003b1dac50000ec765190ecdb45
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b140000383056366d9b2800059b6ad694500000e0c0000076abe00000029e5a32880766a2056201d9a8a328d9b66ca
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab6cd8db002a3b3636e51936cd8dbac64db3636e5190ecd8db9464000e36eb1900038db002a000e36eb190ecd8db
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013268139) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876037957) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cdb00766d9a3b340018000), (unpackWindows 9 3 5 0x15ac6528c8158c651001f58a25140000), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013268139) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876037957) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 748868937
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf3333403e0cfbc0c03c400c00c3c303030c0d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 748868957
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03e0cf8c3303c4c0d00c3c30f030ccd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 748868977
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ccdf3340f100c3c30f030c0d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2028868997
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf13037c0df0300f100c3030f0c0cf1
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3333cfcf33cfbf3e30fbc3e0cf8c33
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 3308868997
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0dc0c4c3100c3c30f033c31
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0f3cfbf3ec0f833eccf8c33
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 10988868997
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303c03e0cf8c3303c4c0d00c3c30f030ccd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 14828868997
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc03e0cf8c3303c4c0d00c3c30f030ccd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 16108868997
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334c0d3337c3100c3c30f0300f1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330fcc330cf8f3efcf8cf3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 18668868997
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ccdf3340f100c3c30f030c0d
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffc333cfbf3e30cccf3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 23788868997
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc3f0cf80fe30ccc0d3337c0c00c3c3003c403e
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 25068868997
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dff300f1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fc3f33fccc3f03ccc333ccc03e3334fcd0cf8cf3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 748869037
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cf8c33f334c0d3337c3c00c3c3003c403e
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 748869057
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3e33340f13037c3c00c3c30f0c7ccd
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 749029077
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf13037c0df0f00f100c3030f0c0cf1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e00f8c3ef0fbf3e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 749189077
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c4c0dc0c4c3100c3c30f0f3c31
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33ef00803ec0f8f3e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 749349077
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400203c70f100c3c30f0f0c0d
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcf8c3333cf33e00fb03e0cf8f3e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 749509077
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00830233340cdc337ccdc3c7c3c03c7c3000c0c3030f0c0d
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cf03330cf0f33cf833eccf803e3c0bf02c0fbf3e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 749829077
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e00f833efcfbccd3034ccdf0f0030f0c0c3c03c7c02
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 749989077
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f034ccdf3340f100c3c30f0f0c0d
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 750149077
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3337ccdf0080f100c3c30f0f0c0d
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 750629077
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3ef334c0d3337c3c00c3c3003c7c32
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 750789077
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e00f833efcfbccd3034ccdf0c4030f0c3c3c03c7c32
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 750949077
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3ef334c0d3337c3c00c3c3003c7c32
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 751109077
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cfc323337ccd03c4030f0c3c3c303403e
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 751429077
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c4c0d3334cfc00c3c30f0f3cfc
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e00fbc3e0cfbf3e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 751589077
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3ef334c0d3337c3c00c3c3003c7c32
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 748869097
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c33f334c0d3337c3c00c3c3003c403e
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 748869137
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cf8c3333ccfcd0fc4c0d333403e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 748869157
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03e0cf8c3303c4c0d00c3c30f0f0ccd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 2028869177
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403e3037c0d33340f133c7c3000c3030f0f3cf1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cc33f0cccf3fcf8cfef0f833e3cfbcfe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 3308869177
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0dc0c4c3100c3c30f0f3c31
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03fcfe30cccf33cfbf3ec0f833eccf8cfe
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 9708869177
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0f0cf8cfe30ccc0d3337c3c00c3c3003c403e
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 10988869177
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbccd00f8c3e03c4c0d00c3c30f0f0ccd
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cfcfe3cfbf3e33f8c33
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 14828869177
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ccdf3340f100c3c30f0f0c0d
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfcfe3cfbf3e33f8c33
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16108869177
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3034ccdf337c3100c3c30f0f00f1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfcfe3cfbf3e33f8c33
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 18668869177
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3337ccd00f80f100c3c30f0f0c0d
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc33fcf8cfef3fbc33
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 22508869177
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f0cf8cfe30ccc0d3337c3c00c3c3003c403e
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23788869177
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f0cf8cfe30ccc0d3337c3c00c3c3003c403e
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 25068869177
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e03c4c0d3337cfc3ff3c3c00c3c3033f3ffc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f33fccc330ff8ffe33cfc3f
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 2028869197
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccccf00f833e30cc0f1303703c00c3c30f0f0ccd
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 4588869197
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccccfccfb03e0cf8c3333370f13037c3c00c3c3003c403e
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8428869197
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1fcf033c3cf3cfc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cff303cccf3033c33e30ccfcd3c34ccd00f8f33
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 10988869197
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c03e0cf8c3303c4c0d00c3c30f0f0ccd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 14828869197
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333fc03e0cf8c3303c4c0d00c3c30f0f0ccd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 16108869197
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf33403e03c4c0d00c3c30f0f3c0d
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333fcc330cf8f3efcfbc33
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 17388869197
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3337ccd00f80f100c3c30f0f0c0d
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc333cfbf3e30cccf3
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 18668869197
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3337ccd00f80f100c3c30f0f0c0d
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccf3fcf8c33f0cfcf3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 21228869197
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccff0cf8c333334fcd00f8cf3
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23788869197
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0cf83fe30ccc0d3337c3c00c3c3003c403e
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 25068869197
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf300f833e30cc3f3
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 877828877
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4c0d3c34c0c00c0c303cc0f0c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f30803e30cff02f008302cc0b0c2
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 877828937
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0200f80f100c000c3030c0d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 877828957
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f800d00c0c0c03c4c0d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 877828977
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03c40303030c0d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 877829037
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023034ccdf337c3c00c3c3030f00f1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 877829157
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33f308302fc0803e0334c0d3c34f3c00c0c3c03c7c02
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14958308817
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef337c0200f8c0d00c3c3003c4ccd
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffc333cfbf3e30cccf3
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 878628817
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc03ef337c323034030f0c00f13337c3e
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 879428857
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30343f1003700d3333ccc00c00f003300f1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cf8c33f0cc03e00c8c32f0cbc3e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 879428937
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33ffcbf32f3c803e3c340f13034ccc00c030c3f33c32
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 879428957
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdcad6bb3c0000000ca040dc9d6bb3c6be2b5aecf000aad6bb3c6be203aecf1af89d6bb3c000000006000005a47180001a001ecf000a9d6bb3c
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ed238200000021a58006ad76965035e0000e080001ed2382035e75da5140d7ad76945000a0001034002da4740d000003da4d40002d76955
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76427905) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1579d6b5da6e5e75ad76815780eb5da6e5e03ad769f179d6b5da001abb4b2f9f1780075da035e7b4a2780d7aed289e0000bb4aad9f1780eb5da
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaad767cb0372b5d9f2c00a9d767cb037275d9f2daf8ad767cb001b691de8daf880f67cb055eb5ad769b97ad6b5da001a0001e8daf89d767cb
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136659637722) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76449430) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5d8ebb00f65da47b496b59d6b01d7691c0038000), (unpackWindows 6 3 5 0xdc80156be206bc0068000), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76427905) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136659637722) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76449430) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 879428977
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c3300f8c0df0cbccc00c0ccc03c7c3e
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 879429037
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c4c0d3334cfc00c3c30f0f3cfc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e00fbc3e0cfbf3e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 879588817
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c3300fbccdf0c8c0d00c00f13337c3e
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14959748817
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef337c3200f8c0d00c3c3003c4ccd
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cfcfe3cfbf3e33f8c33
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 1069348957
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc303e0c0cc00c2030080302000f8f00d0c3c4300d00cc400300033030cc003c4030d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1070308957
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fcc0cc4ccc00c00f003303cc
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d0fc4ff1303430d
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c418tll c418tlr
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff33f0ccf3333cc0330cf8f3e00f8fcdff3400230f8c33
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1070948957
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc50100000065e140475cf00945e8c1d73c94517a3075cf45145e8c0001c979979d0000745e65e740000000000c00000000065e54000140019795075cf00025e8c
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2951600014002054d8000500064d790000197921c08000065e687020075c945e68f401d745179a3d00000065e4854000079979a1d0075c025e68f4014d00002065
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839053) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d700064f7a0075c97993de875cf4517a3660001c065e5da800077997976a1d73c00008d9875cf0097a3660001de65e5d28000725e69d5e0001d179a757875cf2517a366
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5540000660d73e30094517b5cf8c945145ed73e34514517b00774945e65ac01dd4517996b5cf8c0000240c00150000192b00774025e65ad73e30002517b
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2024102317946) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30091482954) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1e65e01979145e25178025e45e649799000651451251440251000240000), (unpackWindows 5 3 6 0x1d71d73c0007000140000), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839053) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2024102317946) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30091482954) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1071748957
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d3fc4c0d0c3433103c4ccc00c00cc3f30cf1
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccc03e30f80f2ff340320fc8f3e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1071908957
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fcc0cc4ccc00c03f003303cc
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d0fc4ff1303430d
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c421tll c421tlr
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33ccff3333ccc330cf8f3e00f8fcdff3403230fbc33
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1069348977
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f8c0d00c00cc03c4302
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1068869037
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf300f833e3034ccdf334f3e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 15148869097
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd3ff3ffc03c4cfcf3f3c3c00c3c3003f03fc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccf3e00f833efcf8cf3
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1069189177
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c083c200f8c0d00c00fc03c40cd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1133348817
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c00f13034302
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 5037828817
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008f0d03340f100c0c303cc0c0d
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c0fecc0b0c200f8c33
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 5038628817
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8fcdc0c83cd03370cdcf370f1ffc00f1f3c003030c0cf03fc0c0d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf33cf3fe30ccff3c3fb33e03fb03e3cc803e0cf83fe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 15276868837
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e30fbc3ef337c0d333403ef3c40f133c7c3000c3030f030c0d
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3cfc3333ccc3ffff83fe3ff8cfefcf80fef3f8c33
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 15276868857
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ef334c0d333403e03c4c31f0c7c0c00c3c30c0c70f1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3ccc3333ccc3f3ff83fecff80fe3cfbf3ec3fbffe
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 15276868937
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fccf330fc3fe0cf80fe30ccccd03c4c0d3030030f0c000cf03003e
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 15276868957
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c0c00c3c3003c433e
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 15276868977
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3e00f8c3e0cf8c0d3337c0c00c3c3003c7ccd
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 15276868997
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c0c00c3c3003c433e
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 15276869037
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbccd00f833e03c4c0d00c3c30f0f0ccd
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf330fccfffff8c3303f83fe3ff8cf3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15276869057
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8ccdf33403ef0c40f100c3c30f0f0c0d
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf330fccfffff8c3303f83fe3ff8cf3
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15276869097
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fe00f833e3cf8c0d3337c3c00c3c3003c7ccd
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 15276869137
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c0d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccf33fccc3f03f83fe3f3403e0cf8c33
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 15276869157
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c3c00c3c3003c433e
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 15276869177
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80fe00f833e3cf8c0d3337c3c00c3c3003c7ccd
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf330ffc3ffff8c33f3f83fe3ff8cf3
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 15276869197
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff30cc0fe0ff8cf300f8c0d3337c3c00c3c3003c433e
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 17838628817
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03f833e00fbc3e3cf8ccdf3340f100c3c303037c32
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0fcc33f0ccffef3f83fefff8cf3
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 21676869037
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd03c4ffcfff0c0df3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf330cccf330fc3fe3ffbf3e0cf8f3e03fbffe
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 10221828817
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df03430d3c34cf100c033103c4c0d
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff33033fc3300f8c3e30ccf33
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10223428817
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37f0d0c34f0d3334c0d0fc4ff103c403003c033133c7c0d
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3fff3f3ccff3033ff33f0ccf333cf803e30f833e30cccf3
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 15340869037
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f13034ccdf0f0cfc00c3c3030f3cfc
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff30cccf30cf8f3efcfbcf3
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 15340869177
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe3cfbf3e00f8ccdf33433e03c4cfcf3f0c3c00c3c30f0f0c0d
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff3ccc3333ccffef3f83fefff8c3f
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1081828897
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c43f1303400c00c00f00fc030c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc33e3f340c200f8033
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 249829097
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300ccc2030b0c200fb0f1303703c00c003c03c7002
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1145829097
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343f13034f0d00f033c00c00f00fc00f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf3030803e0f34fcd0c0833e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 14266308817
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc003030c0c2000830200f8c0d03c400d30c403030c0031f0c40cd
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14330308817
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80c330340cd00c0c3003c4302
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14394308817
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80c330340cd00c0c3003c4302
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14522308817
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3fc00f13034f3000c0c300cc0cf0
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fc03e0f3430203080c3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14906308817
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80f330340cd00c0c3003c4302
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 15162308817
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03340f10fc4c0d33c03f000c0c303cc0ff0
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f030803e0f34fcd0c0833e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 15226308817
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343f13034f0d33c0ff000c0c303cc00f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f030803e0f34fcd0c0833e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 16762308817
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff03e330803ec00cc02030b0f100c00f130370c2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18042308817
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8cfe30f83c200fbc3ef037cf130340f100c303033c40c2
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc0300ffffe0ff8ffe300fc3f
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 187108817
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8303303403003c40c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1595108817
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0c200c00f1303403e
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 14395108817
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f000f80c0300c0c00cd00c0800f1000c030300c03400c2
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 507108817
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc37ccdf037ff13034f0d03c4f31fcc4c3100c0031f0c7cf1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83030ff8cfef3f8ffefcfbc3e3cf803e03083c230f80fe
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 827108817
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c34ff100c00f133c4c0d
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e03f803eff340c20f08c3e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 123428897
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec00fcf2c3c8cf200fb0f13037c0c00c0c0c03c40f2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 443428897
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec00c33203343cd03c8c0c03c4cf000c0c303fc0c0d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 571428897
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f0c03c4c0df3c3ff000c3c30fcc0c0c
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c303c803e3f34c323cc833e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1083428897
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0cc3cd0cc80f230300f100c0cf03fc0c0d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 507429097
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e03c403030f0c0d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1147429097
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30cf80f200fbc333334c0d3c34f3c00c0c3c03c4fcd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1339908857
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f031fc0c400f1f00330031000c0c030300303031
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f2303cbc0f200fc800f2cc3c4300d3c03700f2
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e000fb003e0c0f8f3f2f0fc833f2ccfcbf3f2
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33c300fc03f8c0fef03fb300f
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 3963908817
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4c0df0370f100c303003c4cf1
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc83f2c3c8cf2f3cb3f2
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe30fbc3e03f8cfe
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c03303cccf
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 4603908817
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c83cf2003c8c0f2f03c830cdcc33400f1000c0f0300c034c032
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f0c03f300f0cc3cc33ef0cf8003e3f3cbfcf200cfb3033
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 5243908817
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f03ef3c803ec00c0f2c3cb0f100c00f13034cf2
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 9083908817
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c340f133c733000c3030c3c0ff1
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf300cf03303cc3e3cf83f200c80f200f80fe
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 9723908817
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c400d3037cf000c3c30fcc3ff0
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f30ccf33303c03e3f3403203c833e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 14139908817
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cf8c3f03c8ccd3f3403e3037ff003c7f3000c3c30f3c0f0d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 16763908817
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200fbc0df0c80f233c7cf100c303003c4c0d
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3ff3f83fef0f80fe33f8ffe
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def c479M : Machine 4 := unpackMachine4 17403908817
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbf0cd3c0c8300d000c3f030003c4f0cd
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fbf33e0c3f8333e03fc8003e3c0f8f33e
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff8f3fefcff803fe0f3f8fcfeff3f833fe
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc3cff0cffc303f3fffbfffefc0cc30ff
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 18043908817
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03c83f200fbcf130340f100c303033c7c0d
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff8c3f
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 20539908957
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc34ff13037c0d0cc40f100c00cc0f30cf1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe30fcf3f00f8c3eff340f20fc8f3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 20539909037
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33e30fc0f23c34ccd3f3403e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 124708857
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c803e03c4c31f0c40cc00c000c00c400d
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 124708957
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34ff13037c0d0cc40f100c00cc0f30cf1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8f3e03f83f2f337fcd03c803e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 124709037
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037ffc03c43fc03f0cfcf3f0ffc
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf83f200fbfcd3337ccd3f340f2
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfefcf80fe33f83fe
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 124709057
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c803e03c403003f0c0d
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 124709077
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c333f8c3e03f83fe0fc8c0d03c83fc00c00fc03c403e
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 508708817
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c34cf100c033103c4ff1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e03f803eff340f20fc8c3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 764709037
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd3034f0dfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3f80fe33f83fe3cf803e0cf80f23f37fcd0fcbf3e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 764709057
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c340f100c0cfc3ff0c0d
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03f803eff340f20fc8c3e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 764709077
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3fbc3e33f83fe0fc8c0d03c8ffc00c0cfc03c403e
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 125029037
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff000f033c03c0cf000c0c303cc03f0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30200f833e33343cd3034f0d0334fcd
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 125189037
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3033430200f80f100c0c3000f0c0d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 125349037
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302030803e03c4c0d00c0c3000f00cd
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 125509037
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3033430200f80f100c0c3000f0c0d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 125829037
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c0803e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 126309037
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e000c3cd3034f0d0334302
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 127109037
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d033703c00c0c3000f00f1
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03eccc8f32fccb03e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 127429037
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403c0cf00f103c0cf000c0c303cc0ff0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc803e0cf83cd3c340cd3334fcd
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 127589037
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30cc803e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 127909037
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30cc803e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00f1
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 125509077
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f00300fb03e030f0f1303703c00c003c03c4c02
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 127589077
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33fc803e3cc8c320cc8cf20334c0d3c3433c00c003c03c43cd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 7804869097
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03433f10c0340cf1003c430f10f3c4003c303c0ccf000cc00030300c0cc3030cc00c3c
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c00c30033c3c030ccf830030cc0c0c3e000f8303e3c334fc0d0cc34f30d3f3343c3e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 9084869097
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cc3ef03403e300c0f133c403c00c30300cc4c0d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 20604869097
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03400f10c3c40ff1000f00f3c000c0c03000fc0c0fc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0cc30cf0f303f03cf830030cf34003e0c0f800c3
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 21884869097
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034ff130343f1c3c4cf1cfc733cc0f033cc3c0030c0c333000f00f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fc0c3300cf03c30f33e30f833e00fbf0d3337ccdc0f8f3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 14397028817
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ff003c43f103c0cf000c0c303cc03f0
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33e030c03f3f343020334ccd0f3403e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14397188817
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0803e030cc0d00c0c3003c40cd
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 14397348817
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80c330340cd00c0c3003c4302
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 14397508817
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0803e030cc0d00c0c3003c40cd
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14397828817
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0c080cd0f3403e3034ff003c4f3000c0c3033c0f0d
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14398308817
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc003e0300c03030c03400cd000c03030003c40302
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 14399108817
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0ccb0f100c0c3003c4c0d
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3fcc803ec0fb0c3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14399428817
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10fc4c0d03c0cf000c0c303cc0ff0
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cf80c300fc33233343cd3f3403e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 14399588817
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0cc80cd0f3403e3034ff003c4f3000c0c3033c0f0d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 14399908817
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0cc80cd0f3403e3034ff003c4f3000c0c3033c0f0d
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1788868837
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033fc0d00f8c3e03c4cf100c000c0cc4c0d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1788868857
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c0f800c33c03430f10c034003e00cc4f031fc0c40031000c0000c0c0c400f1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 1788868897
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00030030c003e0c034f00d0c0f800f1fc0c403310c0c400300003000313c0c430f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1788868937
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033fc0d00f8c3e03c4cf100c000c0cc4c0d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1788868957
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c433103c403100c000cc030c31
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fc3ef03403e30f80c3
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1788868997
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00030030c003e0c034f00d0c0f800f1fc0c403310c0c400300003000313c0c430f1
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 1788869057
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c00cf000f8300d3c034303e003c7f03100cc43031000c0003c3c0c430f1
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1788869137
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf10fc433c00c00f000f0331
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e030c03e3c37f0d3334c3e
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1788869157
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033fc0d00f8c3e03c4cf100c003c0cc4c0d
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 1788869197
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033fc0d00f8c3e03c4cf100c003c0cc4c0d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 3069828817
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf000803e30f800d30340f100c033133c7c0d
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 3071428817
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0fc400d30340f100c00f00cc4cf1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f833e030c0323c37f0d333403e
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4348868817
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80c333c4c0d00c033103c7c0d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 5628868817
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00c30003c303e3c034003e0000c30f100cc400f13c0c40030000c43031fc0c4300d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 8188868817
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033c03e3c37f0d30f8cf1303433100c033003c7c0d
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 9468868817
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80c333c4c0d00c033103c7c0d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 10749828817
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033c03efc3430230f8c0df0340f100c033133c4f0d
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10751428817
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0343f130340f100c00f00cc4cf1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e030c03efc34ccd0cc8c3e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 12028868817
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d3034cf1f3c7c0dfcc43313cc4c3100c0031f0c40f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c0c3003c00330fbc3e0c0fc0f
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 14588868837
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fff03403e30f80f133c4c0c00c30300cc4c0d
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 14588868857
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c7f03100cc4c031000c0300ccc0333031
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00c3003fc303e0c034f00d000fb303e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 14588868897
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0cc40f133c4c3100c0c0cf033c31
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ff00300f8c3ef0f80c3
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 14588868937
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fff03403e30f80f133c4c0c00c000c0cc4c0d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 14588868977
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303ffc0d00f8c3e03c4cf100c0c0c0cc4c0d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14588869037
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0d0cc40f133c7ff030f3f3000c3c30f3c0f3c
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff30f833e3cf8fcdff34ccd3c37f0df33403e
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 14588869057
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3e00f8c3e030cc0d03c4cf1f0c403030f3c3c0cc7c0d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 14588869097
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00f8c3ef00ccf1303433100c0c3c03c7c0d
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 14588869137
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d33c43f13fc40fc0cc4c3c00c03f03cf00f1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fcc3e0cf8f3e3f37fcdfc34ccdf33403e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14588869177
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34ff13037c0d0cc40f100c0c3c3cf0cf1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f80c30f0cc3ef337fcd00f8f3e
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 14588869197
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303ffc0d00f8c3e03c4cf100c0c3c0cc4c0d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15868868817
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80c333c4c0d00c033103c7c0d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 17148868817
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80c333c4c0d00c033103c7c0d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 18428868817
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff30fbc03030cc0df0340f100c033133c403e
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 20988868817
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34ff13037c0d03c4cf100c03f00cc43f1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80c3ff3403e3337ccd3f34c3e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 22268868817
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cf80c300fbf0d3334c3ef0343f130340f100c033133c4f0d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 23549828817
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3fc4c0df0340f100c03300cc4cf1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e030c03ef337fcd0f08c3e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 23551428817
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc34ff13037c0d03c4cf100c03f00cc43f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80c30fc803ef334fcdff34c3e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 24828868817
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df034cf100c033103c4ff1
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0cc3ef337fcd00f8f3e
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 573188817
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf80c3303403003c4302
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 8254788817
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033c03efc3433230f8c0df0340f100c033033c4f0d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 21054788817
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d33c43f100c03f003c4ff1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80c30cc803ef334fcdff34c3e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 8444868837
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4f0c03c4cf1ccc30f000c30300cc0c0c
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cfccdf034f0dfc3403e
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 9724868837
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cff03403e30f80f133c4c0c00c30300cc4c0d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 18684868837
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1f3c43f1c3c7fcc03c4cf10f330ccf333f0ccc30f0c03333cc
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf833eccf8c3e00fb03ef0f8fcd3337ccd3c37ff13037c0dfc37fcd
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfffcffc3f3cfc0ffffcccf3f3cc0f3f0cff33c3ccc3f
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 21244868837
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff13034cf13c300f10fc43f0cfc333000c3030c3c0c0c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30f833e3cf8fcdff34ccd3c37f0df33403e
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 22524868837
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff130340f133c43f1c3c0c0c00c3030ccc0f0c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80f3f33403e3c37f0d3334c3e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 765028877
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f300fb03ec3cf0f13037c0c00c0c0c03c7002
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 765508877
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c0d03370cdf0300f100c0c3030330f1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecc08f02fc08033
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 765828877
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c30803e0c080cdc00b3023034f0c03c4f3000c0c303030f0d
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 766148877
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0200f8c0d00c0c0c03c7002
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 766308877
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f0c03c4c0df3c3ff000c3c30fcc0c0c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33e30ccf33c30b3c23f37002cc0803e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 767428877
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10fc4c0d3fc0c0c00c00f033c0f0c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3f200f833e0ccb3320f34fcdc0cb0f2
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 765188897
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08c0d03370cdf0300f100c0c3030330f1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e3c0bf0200fb033
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 765348897
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08c0d03370cdf0300f100c0c3030330f1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03efc080c2c30b033
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 765508897
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08c0d03370cdf0300f100c0c3030330f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e3c0bf0200fb033
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 765828897
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0cfcc030f0cc3c33c30000c33030030c33330
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c0c0f0333ff00cfc333f00ffc0300c
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0203f34cfcd0cc0803cd0f034c0cd33334c3cd
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0f3333ccc0333000f8c033330ccc333
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 766148897
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c034300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf33003cccc33030f8c03330ccc33020fc08c3cd30334cccd33f34003e
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 767108897
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c0d03370cdf0300f100c0c3030330f1
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e3ccbf3200fb033
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 767588897
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc34300d0f03400f10c0303c0c033c733f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330ccccf33300cc003e030f8cc330ccc8cfcd00cc8cccd303340ccd30f343f32
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 767108957
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3030f0c03c7cf000c3c30fcc3ff0
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8c333ccc0323c34ccd3f3403e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 18684868997
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3030f0c03c7cf000c3c30fcc3ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc33e3334fcd00f8c33
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 764869037
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300f833e3334c0d3c34fcd3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 765509077
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c0d03370cdf0f00f100c0c3030f30f1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecc08f02fc0b033
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 765989077
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f00803e03c403030f0c0d
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 767589077
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300f833ef3cbc32fccbff23334c0d3c34f3c00c0c3c03c4fcd
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 2044869097
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cf0f033cc0f3ff000f0c3cf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df034f0dffc7cf13fc4c0dc3c7ffc03c7cfcfcf30fccff0cf1
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f0ccf33fcfb33e3cf8c33f0fb03e30fbfcdf334fcd00f833e
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcfc33ff0f033cccff03fff3303fcf3c3cccf33fccf0f
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 4604869097
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33e00cf8c33efc334300d3c334003efccf0333c3ccf0303c000c3f030fc0f000f1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccfff3cc3cf33f3cc0ccffc3cc00f33c3ccf0333ccfbf33efc0cc0cf3
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 5884869097
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0ccf0ccf8f033003cc300d3c334303c000c3f030003c4003e
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 8444869097
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0d33340f1fcf3cfcfff0c0d
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cff3303ccf3eff3403e0cfbf3e
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3cccff33ff0f3fcfff3f03c0cf
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 9724869097
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf034300d3c03430f10f0f00331003c43cf1
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e3ff34003e0c0f8fccd3cc34ff0d3c334f3cd
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00f30033cf3330fcf8f0333f0ccff33
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 14844869097
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf334f0d33340f1f3f3ffc3034f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3fffcfc3f03fc0f3f0cff333cfbfcd00f833efcfbcf3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 16124869097
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37cf1f0c7f3103c7ff1
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33e3cfbf3e00f8c3ef334fcdff37c3e
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fccfff3ffc3f03cfcf3ffcff3f
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 17404869097
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033fc003e0ccf8f033003c4300d000c3f0300c0f0f0cd
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 18684869097
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334c0df3f3ffc03c4f0d
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cff3e00f833e3cfbc33
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fff3f30ffc3f3cfc0ff
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 21244869097
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c43f13034ffc33f3cfc0ff3ffc
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333cfbf3ef0cc03ef334fcdff3433e
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3ff3cfff3f0fc0ff
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 25084869097
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3c34ccdf3340f1f3f0ffcfff0c0d
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cff3e00f833e3cfbc33
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fff3f03ffcff
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 765189157
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30200f8c0d00c0c3c03c40cd
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 767109157
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30cf80f30cc80cd333403e3037f3c03c7c3c00c0c3c3cf0f0d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 9724869197
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033fc0d00f8c3e03c4cf100c0c3c0cc4c0d
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 18684869197
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f34f0dfff00f13034ccd
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc330cf8f3efcfbf33
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 6014628817
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f83032000f8300d000c0f030003c430cd
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c0cf30ccf80033003cc000f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 9852868817
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80f333c4c0d00c033103c7c0d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 14972869037
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03ccc3e3334fcd00f833e
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 18814628817
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033fccf8f0330ccf8303efc0f8f33efc0c8f0cdfc33400f1000c3f0300c034003e
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffccfc333f3ccfc303f3c3cff0f3fc0fc00ff
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 2236868937
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf00f8c3e03cccf1303400c00c303003c7c0d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 2236869137
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0d03c4cf10fc70f000f333000c303003c033c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf3cf80f3303c03e30f8ccd3c37f0df33433e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4797828817
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0fc308302cc0803e0334c0d3c34f3000c0c3003c7002
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4799428817
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3c34ccd3fc00f100c00f033c03f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c33e03ccc0fc3cb3f2c0c8332ccc803e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 15036868817
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00f8ccd3f3433e3037ff003c7f3000c3c30f3c0f0d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 17598628817
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f033fc003e0ccf800f30c034f0cd000c3f030003c4f032
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 21436868957
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3fc4c0df0340f133c40cc00c03f00cc43f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fcf3e03ccc3f00f8c3ef334fcdff3433e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 21436868997
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c34ccc00c00f003300f1
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf30cf833303ccc3f
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 21436869037
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc03e3c34ccd3f3433e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1213028857
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300083c200f800d00c00cc03c4c0d
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1213029037
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f0303c0ccf03f3c3f3c0f3f0000c0f0303c3c0fff0
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc033e03cf800f30ff3403c20c03430cd0cf34003e
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1213029057
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f0803e03c403003f0c0d
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1213188817
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3c200f80cd00c00f13034302
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 8893988817
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3fc4c0df0340f100c03300cc4cf1
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc03ef337fcd0f08c3e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 21693988817
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc34ff13037c0d03c4cf100c03f00cc43f1
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80f30f0803ef334fcdff34c3e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1214628837
noncomputable def c617tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc69e054f5131ac0000aa83e9e054f511fa78153d44000f78df490fac0000aa8000000006000038153d24000f38df491fac0000aa8
noncomputable def c617tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e9f78df511fac4e37d44c6b138df510fa7de37d447e9f38df5131a7ce37d447eb0054f5131ac0153d443e9f38df510fac4e37d44
noncomputable def c617tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1076964441412) c617tlll c617tllr
noncomputable def c617tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f51bc717007d2a71c5cd3f4a9c717358d2a71c5c01f4002b1334fd000ac4c3eb178df511fac5e37d44c6b178df51358d000ac4c
noncomputable def c617tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa9a4e0807d00156e1d3f40055b8758d00156e13e9a0001555fa68000555d6351bc71700000003281000a00014371a68000555
noncomputable def c617tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3641401351260) c617tlrl c617tlrr
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3412316093764) c617tll c617tlr
noncomputable def c617trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f51bc6ef807d2a71bbed3f4a9c6efb58d2a71bbe01f4002a6db4fd000a9b60000002a6580002a71b9e00011bc6e7b58d000a9b6
noncomputable def c617trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x178dd20f58d46f17e20000054d20c0004e37483d634a9c5f8807d46f17e2d6351bc6ef807d2a717e2d3f4a9c5f8b4fd46f17e2
noncomputable def c617trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3641401351102) c617trll c617trlr
noncomputable def c617trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc69f38de3ac003ce378eb3e9f38de3adfa7ce378eb3eb0054e3adfac01538eb3e9e054e3adfa781538ebc69e054e3af1ac01538eb
noncomputable def c617trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31ac5e378ebc69f78de3acfac5e378eb7eb178de3acfa7de378eb7eb138de3af1ac4e378eb000f78de3adfa7de378eb
noncomputable def c617trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077045065963) c617trrl c617trrr
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940914923) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74355586) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178de71b81538de2a9c40050000), (unpackWindows 11 3 5 0x1ac6b4fd00fac6b0fd60fac634f7e9e7d3c0038000), c617t⟩
theorem c617tlll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlll.values = true := by
  decide +kernel
theorem c617tllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllr.values = true := by
  decide +kernel
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1076964441412) c617tlll c617tllr (by decide +kernel) c617tlll_closed c617tllr_closed
theorem c617tlrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrl.values = true := by
  decide +kernel
theorem c617tlrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrr.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3641401351260) c617tlrl c617tlrr (by decide +kernel) c617tlrl_closed c617tlrr_closed
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3412316093764) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trll.values = true := by
  decide +kernel
theorem c617trlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlr.values = true := by
  decide +kernel
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3641401351102) c617trll c617trlr (by decide +kernel) c617trll_closed c617trlr_closed
theorem c617trrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrl.values = true := by
  decide +kernel
theorem c617trrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrr.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077045065963) c617trrl c617trrr (by decide +kernel) c617trrl_closed c617trrr_closed
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940914923) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74355586) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1214628857
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300f833e30c8f0d33343f230340f1c037f3000c3c30333330d
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1214628877
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f3cffb0fe0ff80f300f8c0d0fc8fcc00c0ccc03c703e
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part160
