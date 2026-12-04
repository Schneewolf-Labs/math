import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part102
noncomputable def c0M : Machine 4 := unpackMachine4 704704837
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cc1003700d30300c100c303030c30c1
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c0b302000b0023008f02
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 704704857
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c1003400100c0c303033001
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf302000b0020c08f02
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 704704877
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303cf302c0083023c0b0cd00340cd030403030c0c0cc304002
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 704704897
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33400d03340c100c0c3030330c1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf02c008302cc08033
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 714304977
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c0c3030300cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 746304977
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203070c100c0c30303000d
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc03e0c0b3023c0b03e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 4544704997
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0020c08033030400d00c0c3030300cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 16064704997
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1c30400d000700100c0c303030c01
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03fcc08f02000b0020c08033
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 17344704997
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203070c100c0c30303000d
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300fc0330c0b3023c0b033
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 733505037
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c00304303c3cfc0fff00ccf03f303c3c0f030000c030300ccc0fcf0
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033cc003300c380f0e030cc3fcd000080ccd0033430cd0cf340302
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 765505037
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100034303c0ccf03f3c3c3c0f3f0000c030303c0c0fff0
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f3e000cc00f30000803020c33433cd0ff34033e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 704705057
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1c30400d000700100c0c3030f3c01
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc0803303cf302000b0020c08f02
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 704705077
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200340cdc3340c100c0c3030f30c1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf02f008302cc0bf02
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 707905097
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd00340cd3f043c1cf07fc103070f030f3c3000c0c3003c30c1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3fc3b30e3c38033fc0b3023c0b002f3340020c0830e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 711105097
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33400203370cd33340c1c307c3000c0c3030f000d
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033f0cc30ecc38f020c0b302fc08f0e
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 717505097
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33400203370cd33340c1c307c3000c0c3030f000d
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033f0cc30ecc38f020c0b302fc08f0e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 727105097
noncomputable def c16tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x128d996ab08a6201daac01288076ab08a63665aac2298800048c00000000602293800018003a20000600128800048c
noncomputable def c16tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806298dab64d404a36ad9352298d9964d404a36adaac229880764d404a201d9350128d9964d4
noncomputable def c16tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377493736112) c16tlll c16tllr
noncomputable def c16tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x932ccb4500243b32d15314b2ccb459452cb32d153148eccb454c52000ec765148003b1d001c000ed165148eccb45
noncomputable def c16tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24cb56d15314b2d5b459452cb56d165148ed5b4594535b32d1400956ccb454c523b56d140090ed5b45
noncomputable def c16tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264000837) c16tlrl c16tlrr
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872205) c16tll c16tlr
noncomputable def c16trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x128dab66268a636659898128d9966268a636ad989a298807662694535b56d1400956d5b4500000029c481288076626
noncomputable def c16trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24000e36d31480038db9452000e36e51480003830001665a5280005ab694a4c520000e0c00700008ab
noncomputable def c16trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 485690) c16trll c16trlr
noncomputable def c16trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x255b3236d314d6cc8db94535b3236e514b2cc8db94523b3236c0090ecc8db4c52cb3236c00932cc8db
noncomputable def c16trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x255b5636d314d6d58db94535b5636e514b2d58db94523b5636c0090ed58db4c52cb5636c00932d58db
noncomputable def c16trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311188539611) c16trrl c16trrr
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311188502747) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264037701) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16adaccb0076adaacb5476ad6cc65983b300018000), (unpackWindows 7 3 5 0x48128c531001d28a53148000), c16t⟩
theorem c16tlll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlll.values = true := by
  decide +kernel
theorem c16tllr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tllr.values = true := by
  decide +kernel
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377493736112) c16tlll c16tllr (by decide +kernel) c16tlll_closed c16tllr_closed
theorem c16tlrl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlrl.values = true := by
  decide +kernel
theorem c16tlrr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlrr.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264000837) c16tlrl c16tlrr (by decide +kernel) c16tlrl_closed c16tlrr_closed
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872205) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trll.values = true := by
  decide +kernel
theorem c16trlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trlr.values = true := by
  decide +kernel
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 485690) c16trll c16trlr (by decide +kernel) c16trll_closed c16trlr_closed
theorem c16trrl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trrl.values = true := by
  decide +kernel
theorem c16trrr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trrr.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311188539611) c16trrl c16trrr (by decide +kernel) c16trrl_closed c16trrr_closed
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311188502747) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264037701) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 730305097
noncomputable def c17tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229beab8ab004afaae2ac012b8078ab08a6f8ae2ac012be2b8ab08a620001230128800048c00000000602293800018003a2000060229b8078ab0
noncomputable def c17tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a638669350128e2b84d48a63aae1350128eab84d48a6201e135012880784d404af866aac229be99aab004afa66aac2298e2b84d4
noncomputable def c17tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2378306267824) c17tlll c17tllr
noncomputable def c17tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x243c571740070003c454c523c571765148f15c5d000800014353148003c1d8a63a669350128e99a4d40000000c8065148003c1d
noncomputable def c17tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4a38ae189a298807862604a201e189a298e2b86269452cd571740093355c5d94535c571740095715c5d4c52cd57174000000a712
noncomputable def c17tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264300125) c17tlrl c17tlrr
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79693456596) c17tll c17tlr
noncomputable def c17trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c535c335193148f0cd4694523c335180090f0cd468a63a669898128e99a62604a3aae189a298e19a62604a38669898000007893a
noncomputable def c17trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94520000e0c000619a94a0001a66a52931480003830024cd3351800062b894a00255c33519314b34cd469452cd335180006ab894a
noncomputable def c17trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548214844742) c17trll c17trlr
noncomputable def c17trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c52cd5638d314d7158e394535c5638c00957158e34c523c5638e5148f158e34c52000e38e51480038e30024000e38c0090f158e3
noncomputable def c17trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24cd32fac009570cbeb4c52cd32fae514b34cbeb00243c32fad314d70cbeb0024cd5638d3148f0cbeb94523c32fae514d70cbeb
noncomputable def c17trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548177393891) c17trrl c17trrr
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879050411) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377510520358) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x699ac335aae315c007866ab5c5478ab34cae183c300018000), (unpackWindows 7 3 5 0x48128c531001d28a53148000), c17t⟩
theorem c17tlll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlll.values = true := by
  decide +kernel
theorem c17tllr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tllr.values = true := by
  decide +kernel
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2378306267824) c17tlll c17tllr (by decide +kernel) c17tlll_closed c17tllr_closed
theorem c17tlrl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlrl.values = true := by
  decide +kernel
theorem c17tlrr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlrr.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264300125) c17tlrl c17tlrr (by decide +kernel) c17tlrl_closed c17tlrr_closed
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79693456596) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trll.values = true := by
  decide +kernel
theorem c17trlr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trlr.values = true := by
  decide +kernel
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548214844742) c17trll c17trlr (by decide +kernel) c17trll_closed c17trlr_closed
theorem c17trrl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trrl.values = true := by
  decide +kernel
theorem c17trrr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trrr.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548177393891) c17trrl c17trrr (by decide +kernel) c17trrl_closed c17trrr_closed
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879050411) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377510520358) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 743105097
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x23337ccd033400dc0370cd33040c1c307c3000c0c3030f3cc1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f300ccf3efcfb0330cf8f02fc08302300bc02cc0b33e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 749505097
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400d0334ccd30f3c3c00c0c30f0c00c1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333cff3e0c0833e3cf8033
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 759105097
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2358d9b6ab404a201daad23588076ab404a366daad0128800048c00000000602293800018003a20000602358800048c
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251ab6cdb45946a3b36d16b1a8ecdb450024db36d140070003b45000800014365148003b1dac52000ec740090ecdb45
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b14800038304a366d9b5a358d9b66d694520000e0c000007693a00000029c4812880766a68d6201d9a9800059b694a
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1ab6cd8dbac6a3b3636c00936cd8db946adb3636c0090ecd8db0024000e36e51a80038dbac6a000e36e51a8ecd8db
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879050411) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962108504901) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cdb00766d9a3b340018000), (unpackWindows 9 3 5 0x5635946a004a3588251001d58a65148000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879050411) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962108504901) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 714305177
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e033800d0334c3c00c0c300304002
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 746305177
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f0080cdc33400203070c100c0c3030f000d
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f330f80fecc08f02fc0b0fe
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 15232704837
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302c008c02c33700d033400233040c1c304c3000c3030303000d
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc3cf03303cc03f3f083c2cf0b0c23c080c23308033
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 15232704857
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c0b0cd00340cd000b0010304c0c00c0c3000070c1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f300ff3c23f0b0c23c080c20f08033
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 15232704877
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334002c00b0c10034c0c00c0c3003040cd
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cc03fcf08fc2030b0c20f08033
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 15232704897
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0b002c3340020c0b0c10034c0c00c0c3003040cd
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03cf0f3c0fcfc200cc3c2c308cc2cf0b033
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 15232705057
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008302c33400d03340020307001f004c3c00c0c3000070c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc3cc03303cc03f3f083c2cf080c23c0bf02c30bfc2
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 15232705077
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02cc08f02f008002c00830203370c10034c3c00c0c3003070cd
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc3cf03303cc03fff0b3c23f0bcc2c308cc20f08033
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 19091904817
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338002030800d00c0330030430d
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3300ccc330ccccf3
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 25156704817
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f3008c0e00cc00dc0340c100c30303304002
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 25188704817
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3337ff0030400d33c3cf000c3c30fcc0ff0
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc33e3cf80330c08f023f340023008c3e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 4226305177
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f33c80f2c3cbcf200cb0c1003703c00c003c0307032
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 5506305177
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d0c340cd00f033c00c0c303cc00c1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f30303cb003300cf03
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 14651904817
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd030400d0c37cf000c3c30fcc3ff0
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fc33e00c80f200f8c03
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 709504877
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdff073c13f0400dc307c0c03040f000c3c30c3c03c1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fc3b30e3c38c33fccb3323ccb032f3340320cc830e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 709504897
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd00340cd3f043c1cf07fc103070f0f033c3000c0c3003c30c1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf3fc3b30e3c3b033fccb3323ccb032f3340320cc830e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 709505077
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333400d3f07fc10337c3c03040f000c3c30c3c03c1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fc38c33f0cff320c3833200cbc323cc8f0e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 709505097
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3f07fc10037c3c03040f000c3c30c3c03c1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fc38c33f0cff320c38332f3340323cc8f0e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 712704817
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320c3800d00c3c300304ccd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1995904817
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334032003700d33370c13307c3000c30300307cc1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303cf0efc38c33c3c830e30cbc3203cb30e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 3275904817
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc38c3303c8032c0c830e00340c1c30400100c3c30c004ccd
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 4555904817
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c30ec0c80f2cc3800d33340c100c3c30c304032
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 9675904817
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38c330034ccd00c3c300304032
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 10955904817
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0f2003830e0034ccd00c3c300304032
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14795904817
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20c38c330034ccd00c3c300304032
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 16075904817
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370c10034ccdc007c0100c3c3000040c1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3c3bf0e30cc30ec0c80f2c3cb30e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 17355904817
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00cb0c100c3c30030400d
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc38c33f0cf30e03cb0f20c38f0e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 18635904817
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00cb0c100c3c30030400d
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0ec3c830ecc3bf0e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 23755904817
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f003830e0338ccd00c80c100c3c3000340f2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 719104877
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cc30e00cb032cc3b0c10034c0c00c3c300304ccd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 719104897
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233340cdc337ccdc307c0c0307c3000c0c30303000d
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0ccc33c3cf30e3c3bf32ccc8f320c3bf0e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 719105077
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034ccdf3340c100c3c3030f30c1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303ccf0ef0c830ecc3bf0e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 719105097
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034ccdf3340c100c3c3030f30c1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cff0e0c3b30e3c38c33
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 725504817
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3300c8ccd3f3430e0037ff00307f3000c3c30f3c030d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 728704817
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc30cd000c8030e00c0400c1000c0f03003004000d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 731904817
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3300c8ccd3f3430e0037ff00307f3000c3c30f3c030d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 735104897
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c5f0940088003c4d54d4000f094002000060d3cd4000f095f350003c2501e601e15726f9800050c001201e2f401198000180000000006026a480001809aa600014300000003201
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7cde000e78c0038f179e33cde000e78c00880009b33cd4000e78d53780039e37cd4000120c0000078a4654d4000120e6a980787aa0000003224807980787aa9be601e1ea80000f14483
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103777154) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c5c0018000), (unpackWindows 12 3 5 0x9be7354c07980117cdea9bcf37be6a54d479a80038000), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103777154) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 735104937
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fcc3c30c0cf033f0cffc3f30f3c3c3000c0c303cc000c
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc330c380333cccfcd00c80cd003430d3334332
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 735104957
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0dff33f0cf3300c1ffc3f30f3c3c3000c0c303cc3c0c
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc330c380333ccc0320cc8ccd3c340cd3f3400e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 735105137
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3c3cfcf3cfc0fc3f30f3c3c3000c0c303cc3ff0
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf300cc3320c38c333f34ccd0f3430d0f0400d0334032
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 735105157
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f0f3f3cf3f3f30f3c3c3000c0c303cc3ff0
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff300ccc333ccc0320cc8ccd0c340cd3f3430e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 741504877
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccdc30400d3f33fcc03040cd
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8f32fccb03ec0c83323f37fcd00cb332
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 741505077
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cd0037ffc0304ccdf0f0ff0ffc0cf000c3c30f3c3cfc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cfcfefffbc333cfbc3e0cfbc32ff340320ccbf3e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 744704817
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400dc034cc100c3c300307cc1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff3e30cc33e00c8c32f0c8f3e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 2027904817
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400dc034ccd0304cc100c3030f0c3cc1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ff3e30cfc33f3c833e30cbc3233c8f3e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3307904817
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc30400d333700100c3c3000040c1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3e30cc33ec0c8cf2f3cb33e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 4587904817
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3370c100c3c30030400d
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff3e30cf33e33cbcf20cf8f3e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 9707904817
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ccdf3340320034c0d00c3c300307c0d
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ff3e30cfc33f0f833ef3c803e30f8f3e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 10987904817
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334032f0c800d00c3c300304ccd
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0ccf3e30fbc3e0cfbf3e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14827904817
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3f3cfbcf20cfbf3e00c8ccdf3340c100c3c300034cf2
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 16107904817
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370c10034ccdc007c0100c3c3000040c1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3cfbf3e30cc33ec0c8cf2f3cb33e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 17387904817
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0ccf3ef3c833efcfbc32f3340320034030f0c00c13334cf2
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 18667904817
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30cfc333cfbcf20cfbf3e00c8ccdf3340c100c3c300034cf2
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 22507904817
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf20cf8c330034ccd00c3c300304032
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 23787904817
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334032f0c800d00c3c300304ccd
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f8c33f0cff3ef0f833e3cf8cfe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 751104877
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33400d33340c100c3c30f0330c1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec0c833eccfbf3e
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 751104897
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd33340c1c307c3000c0c30f03000d
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccf8f320ccb332fcc8f3e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 751105077
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc0323337ccd0304030f0c3c3c0037c32
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 751105097
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c33f33400d3337c3c00c3c300304032
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 757504897
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b140003b1da450000ec74002000050d0000000c8040005a6320100083b4d4362d8800040c8d2200010300f8800018000000000602283800018000003b4c6000f88076a4c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa45a000e36df1a00038db001e00022ac0078ed38ab6c5a000e36c00000769be6c500000e0e2d880766a200000029e480005a6a7928d2201d9a8a9140000383
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013281093) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b4c0018000), (unpackWindows 10 3 5 0x1f1a469103e316c4007d22d6c5b48a1b140000), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013281093) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 760704817
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3300c8ccd3f3433e0037ff00307f3000c3c30f3c030d
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3323904817
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc0320c33730cd000cbc0c10003400c1000c0f03030307000d
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f0c0cf30330cc3c033e30cf8fcf20f3cb3cf2ff3cbc33e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 4603904817
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c83cf2300c8c0f2f03c830cdcc33400c1000c0f030000340032
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3f3033cc03c330f30cfbc33e3f3cbfcf200cf83033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 9723904817
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340c10037cf000c3c30fcc3ff0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c33e3f3403203c8c33
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 11003904817
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd030400d0c37cf000c3c30fcc3ff0
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c33e00c80f200f8c33
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 14843904817
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340c10037cf000c3c30fcc3ff0
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fc33e3f3403203c8c33
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 16123904817
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12cc4e080000ed138200011cc4e0807ac65296501ea3b4659407ada3296501eb294a594f558003b3d3d5800010340058003b3d0000000c804000000018002de0000602ab780001800008000103407a8003659
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf2966b1c003da39ac7000f1966b1cf5580007a3000f294b35800580007a3000e01dab1c003da32cd601ea00216c80038ed1cd6000001da2b80005a3989e000119662780004a5989e01ea01da2b8003c652cd6
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34194) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x252cc659b47201da5294652b4643b440018000), (unpackWindows 5 3 5 0xf53d56002c0038000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34194) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 17403904817
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0323c3c8f0cdfc334003200304000d000c0f030fc0c030cd
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf8033e0ccf8f33e00fc80ff2033c8fcf2ff3c8f03e
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe0fff833fe3cffbf3fe3f3fbfcfe3c3f80cfe0f3f803fe
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30ff0f3fc33fffc0fc333fffff83033fc0cff33f
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 23803904817
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c800d0c34ccdf3c3ff000c3c30fcc00c1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0ff8c330fc833e03f8f33
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 767104857
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdf0304000dc0037f30c00304330c000c0f0303cc30c0c1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3033cc3cf3cf3cfc33e0c0cc033e300cbc03230cfb3033
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 767104897
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc30330c3cc33300c000c330303c0c3f00c
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc800320ccc830cd00034c0cdf033730cd
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c91tll c91tlr
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cc0cf33c3cff0f30f3ccc0f3f00cc3033f0cfbf33200cf8c33e300cfc0f3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 767104937
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10030c0c3c33cf000c3c30fcc3ff0
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc0320c34ccd3f3433e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 767104957
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc0320c34ccd3f3433e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 767104977
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3030f0c0307cf000c3c30fcc3ff0
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc03e3334fcd00c833e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 767105037
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c3cf3cf000c3c30fcc3ff0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc0320c34ccd3f3433e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 767105137
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf330cc3320cf8f333f34ccd0f3430d0f0400d0334032
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 767105157
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c13cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330ccf3303cc0320cc8ccd0c340cd3f3433e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 767105177
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10034f3c33f0ffcf3c3ff000c3c30fcc0c3c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccc0f30cf80fe3334fcd00c83fe
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1061504877
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cd3f300c1c3070cc0f30c0c00c0c3003333cc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3f8c33ccc8f3200cb0320cc803e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15106304897
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330cc3330c0c00c0c3033c00cc
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f3400d3f300c1c3040cd
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c100tll c100tlr
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fffcc03f03ffcf330cccf33ccb0320ccb332c0ccff3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1061505077
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3ff0f0f3cf000c3c3033c0ff0
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340c1f3f03fcfff000d
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cf8332ff34032f0c8c3e
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333cfffe33fbcfe3ff8c33
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 6146305097
noncomputable def c102tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc0ff330f0003f300fc303c3c0f0000c000f0c03c030f0
noncomputable def c102tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff30ffc33ff3cffc3cff3f3fcf0ff033fcccff00ffc
noncomputable def c102tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c102tlll c102tllr
noncomputable def c102tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf04c3c1f0f0433c1c030403c13fff3fffc0030703c1
noncomputable def c102tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3403cdc0f34c3cdc0334c0cdfcf04000d00337c0cd
noncomputable def c102tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c102tlrl c102tlrr
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c102tll c102tlr
noncomputable def c102trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccb33323cccbf33230ccbc332c00c80332c0cc83332
noncomputable def c102trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0033c00ccc033cfcc8ff3233ccbcf320fccbff32
noncomputable def c102trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c102trll c102trlr
noncomputable def c102trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003ff3f3c003cc00f0cfcf33f3cc3ccf0f3fc3ccf3f3
noncomputable def c102trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcc33cf0cf3033fc0cf0c33ff0cf
noncomputable def c102trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c102trrl c102trrr
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c102t⟩
theorem c102tlll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlll.values = true := by
  decide +kernel
theorem c102tllr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tllr.values = true := by
  decide +kernel
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c102tlll c102tllr (by decide +kernel) c102tlll_closed c102tllr_closed
theorem c102tlrl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlrl.values = true := by
  decide +kernel
theorem c102tlrr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlrr.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c102tlrl c102tlrr (by decide +kernel) c102tlrl_closed c102tlrr_closed
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trll.values = true := by
  decide +kernel
theorem c102trlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trlr.values = true := by
  decide +kernel
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c102trll c102trlr (by decide +kernel) c102trll_closed c102trlr_closed
theorem c102trrl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trrl.values = true := by
  decide +kernel
theorem c102trrr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trrr.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c102trrl c102trrr (by decide +kernel) c102trrl_closed c102trrr_closed
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 2463104817
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf073f00304cc103c30f000c3030ccc03f0
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3343cdcf3730d003700d0c340cd
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f38fce30cc0ce0cc8f3203c8cce
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fffccc0f0c3fcf33ccff3333ccff3
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15263104817
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3400d0c34ccdf3c3ff000c3c30fcc00c1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccf3330fc03303c830e0338c33
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15298304897
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320ccb0cd00340cd00cbccc0304c0c00c0c3033330c1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcffccf3f3cf0333ccbf3230cf03f
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 67105037
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300c8332033400d0c343cd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 7747105077
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf33c8c323cc8ff20c340c1003403c00c03300cf0032
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 9027105077
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c32030c0c100c003c0c0400d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 10307105077
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf33c83323cc8ff200c800d0c3433c00c003c0304c32
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 11587105077
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1003430d00f033c00c00f00fc00c1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303030c0cf3cc8cf200c8c320cc8ff2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 20547105077
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f0400d0c3433c00c03f000f00c1
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc80c303fcf3200c8c320cc8cf2
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 21827105077
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd003430d03340c100c003c0cf03c1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0c303fccf230c83323cc8ff2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 7747105097
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034fc100370c1ccf00c1330703cc3c003cccc0030c0c03303cc033c
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ccc3033c0c3300cf03c30f33230c833200cb30d03370cdc0c8f32
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 9027105097
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cc32c034032300c0c1330403c00c30300c0400d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 10307105097
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700d33040c1c304fc10cf003cc0f333000c3030c3c333c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc30cf03030ccc33cc8332cccb032c33403230c8c03
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 20547105097
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf0ff000f303cc3c03f000c3030ccc33f0
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343c1cf04fc103070c1c3f03fccff0cc1
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83320f373cdcc340cdc334032
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcf3f03ff0ff330cfc33c0c0c3c30cc3f
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part102
