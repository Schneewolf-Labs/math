import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part161
noncomputable def c0M : Machine 4 := unpackMachine4 1024732877
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfdc008c3d3fc7ff133f43f103c70f1c3c0030f0c00f0f0333f1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 21632732877
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c3c0c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030b0c200cfcfdffc4c3d33f7002
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1038172877
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ccc03c43f1f030cf0f3c00f000c3c30c3c0ccc
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f038033c03bc020038c0ec008ffdfff43fd33f7cfdcff4c02
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1310172877
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0023c008300e003c4303d000c0f0303c03030fd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 2590172877
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fdc03c4303dfc0c730313c0c400f1f00c70031300c4f00c000c0f030000c43031
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00fcc03cf00ff003f000f3003c300ffc03b300e3c03bf002f0008f0020c038000f
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 3870172877
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0003c0002f0008f002003c4303d000c0f0303c03030fd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 7710172877
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0023c008300e003c4303d000c0f0303c03030fd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 8990172877
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x324e281ad4a0000a06f5a80002810000000ca04a52800028100000000600055800018001620001032a528000281
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19927172c500000c080588006622000a03325180029992cb9cdea0002a6400280038ad2e6e001aac405c80ccbc9
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090061) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x332403300030000), (unpackWindows 10 3 5 0x5c9737cdeb7ad4058d6a5a94a52940028000), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090061) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 10270172877
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0003c0002f0008f002003c4303d000c0f0303c03030fd
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 15390172877
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdfc0c400f10c0f43031000c0f0303c030f031
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f000fc303f3c0fcf00e3c00bf0020c03bf00e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 20510172877
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038003f0c3f7c0023c00800f100fc400f0000c0f0303c030303d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 21790172877
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0023c008300e003c4303d000c0f0303c03030fd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 23070172877
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd000083c3d003c4303d0c3f4f00c3f030fc30000c0f0303ccc0f30c
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf038003f0030bc0c20c0380302f0c0bcc023c0080c023f008f302
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1342172877
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f800cf0000bc0023c00800f10c0f4000c000c0f0303c03030fd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 10302172877
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f43cfd003c4303d0f0f4f00c3f030fc30000c0f0303ccc0f30c
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f800cf3cc0bc0c20c0f8fc0200c080c02f0008f002f300bc302
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 15422172877
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0023c008303e003c4303d000c0f0303c03030fd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 16702172877
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0023c008303e003c4303d000c0f0303c03030fd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 21822172877
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e003fc30fdf0008f002003c403f1000c0f0303c030303d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 23102172877
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd000083c3d003c4303d0c3f4f00c3f030fc30000c0f0303fcc0ff0c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f800ff00f0bc3c20c0f80f02f3c0bcc023c0080c023f008ff02
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 516732877
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cf1f3c7c0c00c3030f0c00f1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300c00e33f7cfdc008c0e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 519932877
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c3c30f033031
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300c00e33f7cfdc00b00e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 523132877
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000cc03303b002003bc0ef3f4c3d33f7c0c00c3c3003c4002
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 532732877
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f4c0c00c3c300033c0c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003300cc0e000b002003bc0e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 535932877
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c31f0c40f13033c0c00c0c30f0c0031
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0ef038c03f3f7002f0f40fd33f400e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 539132877
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000cc03303b002003bc0ef3f4c3d33f7c0c00c3c3003c4002
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 548732877
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3e300c03ef3f700230f80fd03c4c3d303003030c3c30f030cfd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 551932877
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300fbcfdc008c3e30f7c3103c7c0c00c3c3030c4cfd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 558332877
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3ec00803ef0f8c3d33f7c0c00c3c3003c7cfd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 564732877
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3333ccc03c7cf0f0300f000c3c3033c00cc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f03e30fbc3efff7002f3f43fd3ff403e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 567932877
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300fbcfdc008c3e03f40f130f4c0c00c3c30f030cfd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 571132877
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd000083c3d003c4303d0c3f4f00c3f030fc30000c0f0303fcc0ff0c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cf003003f800033f00fc3c20c0fbcf020300bcc0200f083c3e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1038332877
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13333ccc03c7c0c03300f000c3c30c3c30cc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc00ec03803333f7cfd3fc7ff130f7002
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1070332877
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cccf3300cc00c3c30f0330cc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cf00230f4cfdf3f403e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 1159932877
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f100f703d3033c0c00c0c30f0c00f1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccef338c33c0080cec3f4cfdf3f70ce
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 1172732877
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033cf0303033000c0c30f0c3f30
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4f3d03f40f13c33f0cf330c3d
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c34tll c34tlr
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc33333bccef0cf30ec30b00ecc08ffdfff700203080ce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1175932877
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c7c310cc4cf1f333c0c3330cf000c3c30f3c0c31
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33333b00e033bccefff43fd3ff4cfd3cf7f3df3f7002
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1179132877
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00080c020c3f4303d0f0f43cfd3cc30f00c3f030fc30000c0f0303ccc000f1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf0330f33800333f0cfccc200c3bc0c2f0c0800c20330830ce
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1188732877
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333fb00203fbcfe33f40f130f4c0c00c3c30f033cfd
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1191932877
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333fb00203fbcfe33f4c3df0f7c0c00c3c3003c7cfd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 1204732877
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1ff300f10f30cccf330fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cff8c33f3fb0fe33f83fec0fbffdc0083fd33f7cfd3ff40fe
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1207932877
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cf1f3c43f13333ccc00c3c30f0300f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfefff7002f3f43fd3ff703e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1211132877
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f3300ff80fc20c3f8f033f0008303d0c3f4f00c000c0f030003c40cc2
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 3777532877
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f100f703d3033c0c00c0c30f0c00f1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc008c33c3f4cfdf3f7c33
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 8897532877
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c03f303fcc033303308f033033cfc0020c0f430fd00c3000303c0c0f00c003c400c2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15297532877
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cf00230cc0ff33f40f130f4c0c00c3c30f033cfd
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 16577532877
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cf00230cc0ff33f4c3df0f7c0c00c3c3003c7cfd
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 565532877
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13333cccc3c4cf0f3c00f000c3c30c3c3c0c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03fff703200f83fdcff4cfdffc4c3df3f4ffd
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1039132877
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70cc03c70f1c3c3c0c00c3c3003c00cc
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c800e00cccfd3fc7ff130f7cfd
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1055132877
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f1f3330cc33300f1f030cf0f3c00f000c3c30c3c00cc
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c03b03200380333ff43fdcff4cfdffc4c3df3f7ffd
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1077532877
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f103330cc03c70f000c3c3003c3c0c
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3f703200f8c3dcfc4ff1ffc4cfd
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 1087132877
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c03330cccfc0ff000c3c300fc3ff0
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f803ec0f80fe3ff7ffdf3f43fdcff7032
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff8c3303cfcf3
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1176732877
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c3c30f033331
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c80cec338cfdf3c4c3df0f7cfd
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1205532877
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc3c0c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3fb3fec0fbffdc0c80fecff7cfd0ff4c3d3fc7ff133f4ffd
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1208732877
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3fbcfd30f4cfdc0c8ff10fc73f103c4030f0c3c0cc3c7ff1
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 10178332877
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c3c30f033331
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0c8c33033ccfdf3c4c3df0f7cfd
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 22978332877
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303ffcfd30f4cfdc0c8ff10fc73f103c4030f0c3c0cc3c7ff1
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 79452877
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c7cf000c3c3033c3c0c
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff7032c03b3fd33f7cfd0ff4ffd
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 143452877
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7ccc00c4c31f3c3c0c00c3c3033c0ccc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffdc0cb00e0ff73fd30f4cfdf3f4ffd
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 207452877
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13333cccc3c4cf0f3c00f000c3c30c3c3c0c
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038003fff4032c0c83fdcff4cfdffc4c3df3f4ffd
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 271452877
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c7cf000c3c3033c3c0c
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff7032c03b3fd33f7cfd0ff4ffd
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 399452877
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4cccf3300f133c3cf000c3030f0c3c0c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000cffdfff7032f3f43fd30f7c3d33f73fd
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 463452877
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ccc00c7031f3c3c0c00c3c3033c0ccc
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000cffdfff7032f3f43fdc3c4c3d33f73fd
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 527452877
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13333cccc3c4cf0f3c00f000c3c30c3c3c0c
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038003fff4032c0c83fdcff4cfdffc4c3df3f4ffd
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 719452877
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c0c3333ccc33c3cf000c0c30f0c0c0c
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00ccffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 783452877
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31f3c3c0c00c3c3033c0ccc
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffdc0cb00e0ff73fd30f4cfdf3f4ffd
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 847452877
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc3333cccf3c3c0c00c3c3033c00cc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf03230c800ecff4ffd33f7cfd0ff7ffd
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 911452877
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf00e00ccc333ff7ffdf3f43fdcff7032
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1039452877
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13333ccc03c4cf0f3c00f000c3c30c3c3c0c
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380333ff7ffdc0cbcfd0ff4c3d3fc7ff133f73fd
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1103452877
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c7cf000c3c3033c3c0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fff7032c03b3fd33f7cfd0ff4ffd
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 287452877
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc03fff70320ff73fd3ff700e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 927452877
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3333ccc03c7cf000c3c3033c3c0c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cfffdf3f43fd3ff7032
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 111452877
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4cccf3300f133c3cf000c3030f0c3c0c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300cffdfff7032f3f43fd30f7c3d33f73fd
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 175452877
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7cccc0c4c31f3c3c0c00c3c3033c0ccc
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fffdc0cb03e0ff73fd30f4cfdf3f4ffd
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 239452877
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c7cf000c3c3033c3c0c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03fff7032c0fb3fd33f7cfd0ff4ffd
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 303452877
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e000f0033ff7ffdf3f43fdcff7032
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 431452877
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1f333c0c33300f10030cf0f3c00f000c3c30c3c300c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300c0323ff7ffdc0cbcfd0ff4c3d3fc7ff133f73fd
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 495452877
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c403d3333ccc03c7cf03033c3000c0c3033c3c0c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c033ff7ffdc0cbcfd0ff70fd30f40fd33f73fd
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 559452877
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0c803ec0f8ffdf3f43fdcff7ffd
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 751452877
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c7cf000c3c3033c3c0c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff7032c0fb3fd33f7cfd0ff4ffd
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 815452877
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cccf0c40f1f3c3c0c00c3c3033c0ccc
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff7032c0fb3fd33f7cfd0ff4ffd
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 879452877
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0cbc32c0f8ffdf3f43fdcff7ffd
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 943452877
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0cb03e30ccffdf3f43fdcff7ffd
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1071452877
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc3333cccf3c3c0c00c3c3033c00cc
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf03200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1135452877
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f130f4cccf3300f1f3c0c0c00c3c3033c3c0c
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfffdc0cb03e0ff73fdc3f4cfdf3f4ffd
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1295772877
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec00eda7cb7620001030b2c0000a1cecb0000287296c0000180000000006000558000180b7560000600058800040c
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec500000e0b14b0003ee12c500000e0800280038ad0000000ca04002800058da5ba000163696e80038ad
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087008717436) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb2c00076d2a5ba03b65180029dbfdcaa5ba76ff729d8a0007b360000dfedc5805880076a2b762001da8800280ed946
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa59c76ff1bedd90007c37001c76ff1bf14b0000c1f016403b7f8add900edfe2c52cdfeddd80590007c37
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4066260317906) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579664733058) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b7e03b40038000), (unpackWindows 15 3 5 0x14b77b2c1658b3b0076314b3b14b76402cadd880b1a59c00380028000), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087008717436) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4066260317906) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579664733058) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2575772877
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f4c3d3033c0c00c0c30f0c00f1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfceff380cff3c83cef3f703233cb3ce
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 7695772877
noncomputable def c86tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x34398548c92f800e62a097240003c5cdb240003c5c00143984668daf40002e3800010c23a500a4c000100c000000006000a2c000060096f40002e3800026d03a50
noncomputable def c86tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5b590dadf6092f9bdadf600ab43b7ad4c0ab6acdad4c92f90dadf600016ac4bb380a96acda7400ab5bc2c7180a943a1a7080a943b7a7080ab66d0c7180ab43a1ad4c
noncomputable def c86tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6277095645856) c86tllll c86tlllr
noncomputable def c86tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x93aeac4e57c0ad50c2ed8cdaf6acde3680036ac4e5745aeeac4e57c96f43b7e368daf43b7e36896f43a1e36892fa6dadf605b5a6dadf60daf43a1e36896f6acde368
noncomputable def c86tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5bb43aefba097243a17dc492f800ef3905b5800ef390932c3aefba00ad66d0ed8c979e6d0ed8c979dbc2ed8cdb9d0c2ed8c0ad5bc2ed8cdb9dbc2ed8cdb9e6d0ed8c
noncomputable def c86tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10418798128524) c86tllrl c86tllrr
noncomputable def c86tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6277562031968) c86tlll c86tllr
noncomputable def c86tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x97266d0c7f8db266d0c7f893ac3aec1f49725bc2c7f8db25bc2c7f8932eac4bfe85bb6ac4bfe89726acd7dc497243b77dc4db243b77dc4db26acd7dc45aec3aec1f4
noncomputable def c86tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x15bd35a9500166d35a950015bc24a7500166d04a7500150d35a95000225d1a150014003262d0014000160d000211d0a01000281d0a010000c231a1500150c24a75
noncomputable def c86tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c86tlrll c86tlrlr
noncomputable def c86tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5bb66f192f5972473196f9932dbf192f55bb5bf192f5932e6f192f55bb401792f5932d0f192f55bb400e7ac500168636ab5932c00e7ac5932c01792f55bb50f192f5
noncomputable def c86tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x972577dd72ddb2577dd72d5bb6863cf25972625fd72ddb2625fd72d932e163cf255bb6163cf25972477996f99726d6f96f9db26d6f96f9db2477996f9932e863cf25
noncomputable def c86tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 15059349772025) c86tlrrl c86tlrrr
noncomputable def c86tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5928872629) c86tlrl c86tlrr
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 15059289996740) c86tll c86tlr
noncomputable def c86trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x932c00e7be55bb400e7be55bb5bda7bbd932e6da7bbd5bb66da7bbd932d0da7bbd5bb50da7bbd0ab625f77b50ab6d6fdb590ab4779db590ab577d77b5932dbda7bbd
noncomputable def c86trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x343a166aa77800076ebadb240074e7a92f800750865b5800750860014391344e1aa8007426200010b3283692780000e020a4c007222200026c1283697240074e7a
noncomputable def c86trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2619930054146) c86trlll c86trllr
noncomputable def c86trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x77c90d59b12d7c90d59b126bd83b7ab0acfd83b7ab0a1bc90d59b120ab5bf58cee6bd83a1ab0a5b58007c8de0016ab99cd692f8007c8de0ab66c18ceecfd83a1ab0a
noncomputable def c86trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x5b59bd5b13692fa6d5b13692f90d5b1365b590d5b13692f9bd5b136d7ca6d59b12932c3a7d1261bca6d59b1277c9bd59b12d7c9bd59b1277ca6d59b125bb43a7d126
noncomputable def c86trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1909579946770) c86trlrl c86trlrr
noncomputable def c86trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14809047723706) c86trll c86trlr
noncomputable def c86trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0x36acd83ca5aeeacd83cadb266c1fdae9725bf5fdaedb25bf5fdae932eab9f59e5bb6ab9f59e5aec3b7eb826bdaacdab42cfdaacdab4293ac3b7eb8297266c1fdae
noncomputable def c86trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xaca00001c1f7d900001c1f979e6d573dadb9e6d573da7ca00001c1f979dbd573dadb9dbd573dadb9d0d573da0ad50d573da979d0d573da0ad5bd573da0ad66d573da
noncomputable def c86trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10148652090314) c86trrll c86trrlr
noncomputable def c86trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xb3a6d588e797ea6d588e70b39bd588e797e9bd588e7dbe9bd588e70b390d588e797e90d588e7dba00075c9f0a68007304797a00075c9f00503a184cfdbe90d588e7
noncomputable def c86trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x5b183b785d793f83b785d7ad603b7b5577d62acdb557ad62acdb5577d603a1b557ad603a1b5570052acda1075b1aacda10793faacda1077d603b7b557
noncomputable def c86trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 15112493959399) c86trrrl c86trrrr
noncomputable def c86trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11927124188191) c86trrl c86trrr
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6277746241846) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 735633857369) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 7 0x9b69bda436a6d56f550d59b42acdab11bc243083b70eb83a10e6000e001c000), (unpackWindows 16 2 7 0x5bb64ebdb9e5e75b5a4cbdb265c992f96bb0ad42ad0a4c00d0014000), c86t⟩
theorem c86tllll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tllll.values = true := by
  decide +kernel
theorem c86tlllr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlllr.values = true := by
  decide +kernel
theorem c86tlll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6277095645856) c86tllll c86tlllr (by decide +kernel) c86tllll_closed c86tlllr_closed
theorem c86tllrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tllrl.values = true := by
  decide +kernel
theorem c86tllrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tllrr.values = true := by
  decide +kernel
theorem c86tllr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10418798128524) c86tllrl c86tllrr (by decide +kernel) c86tllrl_closed c86tllrr_closed
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6277562031968) c86tlll c86tllr (by decide +kernel) c86tlll_closed c86tllr_closed
theorem c86tlrll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrll.values = true := by
  decide +kernel
theorem c86tlrlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrlr.values = true := by
  decide +kernel
theorem c86tlrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c86tlrll c86tlrlr (by decide +kernel) c86tlrll_closed c86tlrlr_closed
theorem c86tlrrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrrl.values = true := by
  decide +kernel
theorem c86tlrrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrrr.values = true := by
  decide +kernel
theorem c86tlrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 15059349772025) c86tlrrl c86tlrrr (by decide +kernel) c86tlrrl_closed c86tlrrr_closed
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5928872629) c86tlrl c86tlrr (by decide +kernel) c86tlrl_closed c86tlrr_closed
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 15059289996740) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trlll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trlll.values = true := by
  decide +kernel
theorem c86trllr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trllr.values = true := by
  decide +kernel
theorem c86trll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2619930054146) c86trlll c86trllr (by decide +kernel) c86trlll_closed c86trllr_closed
theorem c86trlrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trlrl.values = true := by
  decide +kernel
theorem c86trlrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trlrr.values = true := by
  decide +kernel
theorem c86trlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1909579946770) c86trlrl c86trlrr (by decide +kernel) c86trlrl_closed c86trlrr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14809047723706) c86trll c86trlr (by decide +kernel) c86trll_closed c86trlr_closed
theorem c86trrll_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrll.values = true := by
  decide +kernel
theorem c86trrlr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrlr.values = true := by
  decide +kernel
theorem c86trrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10148652090314) c86trrll c86trrlr (by decide +kernel) c86trrll_closed c86trrlr_closed
theorem c86trrrl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrrl.values = true := by
  decide +kernel
theorem c86trrrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrrr.values = true := by
  decide +kernel
theorem c86trrr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 15112493959399) c86trrrl c86trrrr (by decide +kernel) c86trrrl_closed c86trrrr_closed
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11927124188191) c86trrl c86trrr (by decide +kernel) c86trrl_closed c86trrr_closed
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6277746241846) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 735633857369) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 8975772877
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf10cc4f3100c3c30f033f31
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfceff380cf33cbcf233f7cfdc0c83ce
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14095772877
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f7c0c00c3c3030300f1
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15375772877
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f40f100c3c30f0330f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 20495772877
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c030f3f0fcfc3c0f0000c0f030303c033f0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4f3f1fcfc400f10cf30f3ccfcf3033f1
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbfffdf00c83ffd3c3f7f0fd03ff4fffd
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff003f303fcf3ce3033bc0ce0cf3bf3ce
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 21775772877
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3fc7ff130f40f100c3c30f0303f1
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03fc3cec0c8cf2f3c8fce
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 2591772877
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03c3c30fdf00c8f0f2003c403f1000c0f0303c030303d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 3871772877
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380f0f3c3c803f203fc8303d0c3f4f00c000c0f030003c7c032
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 7711772877
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f430fd3fc3000f10c0f4ff303c0300c30000c0f0303f0c0fc0c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce03c3fcff23ffc833ce3c3c8fcf2f00cbcc32f3ccbc3f2
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 10271772877
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfdf00c83c3d003c4303d0c3f4f00c3f030fc30000c0f0303fcc0ff0c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03c3cfff203fcbcff20cf38fcf200fc800f2f30cbcf323c3cbc3f2
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15391772877
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f4f3f1fcfc4303dfc03000f1000c0f0303c03033f1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0cf38f3cef00c8f0f2fc3cbf3ce
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 20511772877
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd003c403f10c0f4f00c000c0f030033c0ff0c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33ce0ff3bcff2f00c8f0f2f0fc8fff2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 23071772877
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03cfc03f23c3c80cf203fc8303d0c3f4f00c000c0f030003c7c032
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2607772877
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f1c0f4c3d3033c0c00c0c30f0c00f1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cffefff8ccff3c83fef3f703233cb3fe
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 14127772877
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cf2f3c8ffef3f4c3d33f7c0c00c3c3003c7032
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15407772877
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33cbcf23ffbcfdf0f4cfd03c4030f0c3c0c30f7032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 10303772877
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fcf00fc8f0f2033c80ff2f00c8303d0c3f4f00c000c0f030003c40f32
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16703772877
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0323c3c833fe003c4303d000c0f0303c03030fd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 23103772877
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03fffc0323c3c80ff2003c4303d000c0f0303c03030fd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 463932877
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4c3df0c703130c40f1f333c0c3330cf000c3c30f3c0031
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c03bffdc0c8003cff7cfd0ff7f3dccf4f3d33f4ffd
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 495932877
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33dc0f4c3dc3c7ccc03c403df033cf03033c3000c0c3033c0ccc
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc3c0c8ffdfff703e0ff4cfdf3f40fd3cf7f3dc3f73fd
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 518332877
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc70f000c3c3003c3c0c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0e330c30e33f7cfdc0c8f0e
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 521532877
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc38cc3cc3b0320c38f0e33f70f130f7c0c00c3c3003c7cfd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 524732877
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320c3f7c03200cc800f1000c0f0303c030303d
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc33c30c0cc30cf0c330e333c803f203fc80f0e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 534332877
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff00030c0c3cc3f3000c0c30f0c3cf0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf40fd33f40f1fc33cccff30c3d
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ec3cb3f2c038332fff4032c0cb332
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f3ce3c3bf0ec3380c3
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 537532877
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33ff03033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f1f3c7ff1f0c4f31ff3003130c7f31
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcbffdc0cb33233f7cfd3cf7f3d03f4ffd
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fc3b0ce0c3b30e3c3b3ce
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part161
