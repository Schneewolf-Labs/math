import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part102
noncomputable def c117M : Machine 4 := unpackMachine4 21827105097
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034fc100343c1c304cc1cf0733cc0f033cc3c0030c0c333000f00c1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fc0c3300cf03c30f33230c833200cb30d03370cdc0c8f32
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 230304817
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300f833e00c80cd0f343320034ff00304f3000c0c3033c030d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 7916704817
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf00f8cf23fc833e30c830d00c80c100c03300034f32
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 20716704817
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c340cd0f343c100c03f0030400d
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 14339104817
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00c80cd0f343320034ff00304f3000c0c3033c030d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 5827104837
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3030ff00fc33f000330f03cc00f00cc0030c0c0c30ccc0cf0
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1f3043c1c304fcc0304cc10f330cc3333f0ccc30f0c03333cc
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8c3200cb032f0c83cd03370cd0c37fc1003700dcc373cd
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfcc3f00f0c3c0cf0fcccf3f3cc0f300cc333c3cc00f
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 8387104837
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f0c0304cc1ccc30f000c30300cc0c0c
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8f3203cf0cdc03430dcc34032
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 9667104837
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cfc03403230c80c13304c0c00c30300c0400d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 10947104837
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340c13304fc1c3c0c0c00c3030ccc0f0c
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f3203cc0320c3730dc334c32
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 12227104837
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100340c13030f0c3304cf0cfc333000c3030c3c0ff0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc8f320ccf3cd00cb0cd0c3730d0f34c32
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 21187104837
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc10034cc13c300c10f043f0cfc333000c3030c3c0c0c
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30c83323cc83cdcf340cd0c3730dc334032
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 22467104837
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100340c133043c1c3c0c0c00c3030ccc0f0c
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3323cc80f3c3340320c3730d0334c32
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 23747104837
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x136d65f9b3c8db597e6cf1368e5f9b3c8da397e6cf3568e5f9b3c026c0002aa2d1b0000aa800000000600004e5f9b1c0012a9e6c72dab0000aa8
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3568800ab4c4db4002ad30004800ab4c4da2002ad32368800ab4c4db4a9e6cf236d2a79b3c4da2a9e6cf2368aa79b3cd5a2a9e6cf356d2a79b3c
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3671498660668) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dab0153d640000000c806dab4f2fd64026c054f592d1b0153d64b6acfcbf59009b4f2fd64d5b4002ad3009b3f2fd64b46cfcbf592d1b4f2fd64
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x356d0015659000197e4e0b56880156594db4005596636d001565900120055965368801565902580001556d160000555b69800015563688015659
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872205) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2434441194316) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1368e5f97da8da397e5f6a36d000a9b2d5b4002a6c8004e5f97da8da2002a6cb568800a9b20000002a648004800a9b24da2002a6c936d000a9b2
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x356d2a797da0000fc9d20f568aa797da4db4a9e5f6a36d2a797da0012a9e5f69368aa797da4db597e5f6a36d65f97dad5b597e5f6a368aa797da
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670290700250) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dab4f2fcc7026c054f31edab3f2fcc7026d3cbf31ed1b4f2fcc70000054f29c09b3f2fcc70000054d20c0003f2fca700013cbf29ed1b3f2fcc7
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6ac054e3aedab4f2f8eb026c054e3aed1b01538ebb6acfcbe3ac09b4f2f8ebb6ac054f31c09b3f2f8ebb46cfcbe3aed1b4f2f8eb
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099625602247) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82998403) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44536706) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xa9e72fc81539e5efcbc0050000), (unpackWindows 11 3 5 0x1ab6a36d26dab6ad68d809b6ad18da29b440048000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3671498660668) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872205) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2434441194316) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670290700250) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099625602247) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82998403) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44536706) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1987104897
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f033c033000c0c303cc0ff0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d0f073c10c34fcc0304cccfc300cc0f330c1
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc33300cf033cccf3323ccb032cf340320ccbf32
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3f3f3f3cc3f3003f30f
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 3267104897
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd0f0400d0c040c1c30700d
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303ccf32fccb033f0c833200cb03230cb332
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f0cf333fccfc03f30f33cfcf3cfcc0cf
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 5827104897
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd00cb03203370cdc30400d0c343cd
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3c0cc3333ccbf3200cf333
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cfcc3c0cf003f00f0c3f0cf
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 8387104897
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30340cc1000343c0ccffc0300c003073cf0cfcc330f000cc00030cc0c33c30cccc333f0
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf33ccc00f3330cc3f32300ccc333030c8cfcd000c8cccd03c34c0cd30f343332
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 9667104897
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30340cc10003403010c0303c0c0030733f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf33ccc00f3330cc3f32300ccc333030c8cfcd000c8cccd03c34c0cd30f343332
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10947104897
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800c100034c0cdcc030330c000c330300c033330c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf033ccccf30333c00f30cccb3332300ccc0f3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 14787104897
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30cf000c0c303cc0ff0
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3400d3f300c1c30430d
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cf33303ccf32c0c8332cccbf32
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc3fccfff3ff33ff3cf3f3c0fc0ff
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 18627104897
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccbf332f033400320ccc800c100034300c000c33030fc030c0cd
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fff33f033fc3cfffc3cc333ff00cc00f33c3ccf33f
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 21187104897
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0300c0cfc333f00ffc03cf0cf3c030f0000c33030cc3c003f0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34c0cdcff3000c103f0730cccf3303f0c0cc33330ccfc3333cc
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc0f30fccb3f32300cc3332cccc8cfcd30f340fcd000c80f32
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff033fcccff300fcc33f333ccc3f333fcccf3f
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 22467104897
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd3033733c100f0433c100034330cccc30300c000c33030cc03000c1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fcccff303cc0cf3333cf3332300cc03323333400320ccc800f3
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 23747104897
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333200fc8000d3033400320cf303fcc000c330300c03000c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0cff333fcc3ff003cc0ff303fc83ff2300ccc0ff
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 25027104897
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd0f373cd003430dff300c1c3040cd
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333ccc8f32fcc80f3
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 751904977
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ccdf334032f0300c100c3c30303000d
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333cff3ef0f833e3cf8c33
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 710305037
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff030f0f3c03c3cf000c3c30fcc03f0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320cc830e33343cd003430d0334fcd
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 713505037
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333340320c380c100c3c3030f000d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 716705037
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10034ccdf0f0cfc00c3c3030f3cfc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff303cc3f33fccf0e03cb0f20c3bf0e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 719905037
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333340320c380c100c3c3030f000d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 726305037
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c830e333400d0c34fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 729505037
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3c0004301f3c3ff000c3c30fcc0c3c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320cc830e33343cd003430d0334fcd
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 732705037
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c830e333400d0c34fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 735905037
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff030f0f3c3cc3f3000c0c30f0c3cf0
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc830e00ccfcd0c340cd3334032
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 742305037
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83320cf83cd003430d3334fcd
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 751905037
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303cccf33cf80320cfbf3e33340c10034c3c00c3c30f0f3ccd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 758305037
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c3c3cf00c103c3cf000c3c30fcc3ff0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83320cf83cd0c340cd3334fcd
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 761505037
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c833e333400d0c34fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 764705037
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400d0c37ffc33f3cfc3ff00c1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c155tll c155tlr
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cc3fe33fbcfe3ffbf3e0cf8f3e03c8fcdff340320fc80fe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 767905037
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c833e333400d0c34fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 5827105077
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c100034f33cfccf000c1cc0f0333c000c030300c0f3333c
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f2000ccc332f0cc8f0f23c0c80332c03340032c00cb0332
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf33f3ccccf3f33cc3cf3f03cc0cf3003cf00f3303cf0cf3
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cfc003cc00f3033f30cf
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 8387105077
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32030400d0c3433c00c033030f0f3c
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3cff2fcc8cf2f3cbff2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 9667105077
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f300c800d0c34f3c00c0c3c0307c32
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 12227105077
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d0c340cd30f0f3c00c0c303cc00c1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 22467105077
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333ffcf20ccbf32ffc80320c343cd030403030f0f3c0037c32
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 713505097
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3337ccdf0f00c100c3c3030f30c1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cff0e0c3b30e3c3bc33
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 719905097
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3337ccdf0f00c100c3c3030f30c1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cff0e0c3b30e3c3bc33
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 726305097
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0ffcc0f0f0fc3c3fc30000c3f030030c3f330
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040c3c0f0f3fff03cfc3f3f03ffc0303c
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0ff34ffcd000c833cd03034f0cd3f334f3cd
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3f333fccc33330fc38f0333f0ccf333
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 729505097
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100034303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc00f33c0ccfc333cccc00320cc38f3cd3c334fccd3ff343f0e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 732705097
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100034303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc003203038f3cd3c334fccd3ff34330e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 751905097
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cff3e0cf8f3ef0cfccd0034ccdf0f0030f0c0c3c0304032
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 761505097
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x120032b127798078bbc4d6787e2ef2779e1f8bbc9de60001630004e1f8a9c000000006026b480001804d6600006013598078bbc
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3bbf0fc4dacee3c3f136f3b8f0fc4d026afc3f1340003f0fc2500080001836f358003c2500003c3f09409a8003c4d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f074834d6787e1f7a779e1f87debcd6000120c00480787d6000187e0e08000000c8929de601e1eb8004e1f87d6
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f3bbf0f9e3bcee3c3e78c09abf0f9e3aceefc3e78c09a8f0f9e3026a00026ceb3b80039e3bcee000e78eb3b8f0f9e3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1643651) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245853441101) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x187e003c3f0f1e1e00300018000), (unpackWindows 8 3 5 0xbcef59dc09acef34d6779ac0048000), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1643651) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245853441101) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 8518304817
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cc13f0400dccc30f000c30300cc00c1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03ccc32cc370cd00c8f32
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 9798304817
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00c8c323038cc1003430100c3030030700d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 11078304817
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fc1003700dc3c00c100c3030ccc0cc1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cc332c33403230c8f32
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 21318304817
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d0c34fc133043c100343f0cfc333000c3030c3c00c1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff3cc8c0e3c3803230c83cd03370cdcf34332
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 22598304817
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c343c13f0400dc3c00c100c3030ccc0cc1
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e3c380f330c833203370cd00c8f32
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 8527904817
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d000340c0d003043f30cfcc00cc10ccc33c3000cc33030000c030300f0c33330
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f2cc3cb3cf2cccc803320cccb3f32030c80032cc0c80ccd00334c0cd333373c32
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333300cccc33ccf3b30cecf33b3fce0fc38330eccc383c0e0c03b300ecf03b3f0e
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033cc30f33c3c0ccf3003cc3f333fcc0cf3003ccc0f3333cccc0f
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 21327904817
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3233f340032cc0c8c3cd03f04000d00f340fcd
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccf3b3fce300cf30cecfcc8300e0fc3b3cce
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f30fcccff3300fcc0ff
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 870304817
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf803233343cd3f34332
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 886305037
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04c3c3cf00fc03c3cf000c3c30fcc3ff0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc33230f833e0f34fcd0c340cd3334032
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2179104937
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf00c8c3203cccc1003400c00c3030030700d
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 2179105037
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3304fc10cf0ff000f00c133c0f30c3c0c3000c3030ccc33f0
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03cc3323cc8c0f00c83cdcf340cd0c3730dc334c32
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 2179105137
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0400d0304cc10f070f000f333000c303003c033c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf3cc80f3303c03230c80cd0c3730dc334332
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14982304817
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ff003043c103c3cf000c3c30fcc03f0
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30e03ccc3f3f340320334ccd0f34332
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 14985504817
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c830e03cc00d00c3c300304ccd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 14991904817
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c830e03cc00d00c3c300304ccd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 14998304817
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f3430e0037ff00307f3000c3c30f3c030d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 15001504817
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3430103043c1f3c3ff000c3c30fcc0001
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30e03ccc3f3f340320334ccd0f34332
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 15004704817
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f3430e0037ff00307f3000c3c30f3c030d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 15007904817
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3de2b1bdef7f03de2b7bdef7f03de2b000037f03de2b0006f7f03de2b00def7f0000fb00dfcae0000fb1bdfcae0000f3000007a000000000001803de2b00000180000fb0007cae0000fb7bdfcae0
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x869200000001fcc1e0000700f95e6d000071bf95e6d000077bf95e6d01ef11bdefe2d01ef17bdefe2d01ef10006fe2d000040000040d01ef100003e2d01ef100defe2d000070000fe4d
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1ef10007c5d701ef100dfc5d700000e579838300007000089b701ef1000005bf000f77bdfcc46000000010d383000f700dfcc46000007f2bcc1e000f70007cc46000f71bdfcc460000003f98383
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xf71bf958f3000f77bf958f3000077f2bcbe3000f70000f8f3000f700f958f3000077bf98ddf00007001fcbe301ef17bdfc5d70000700f98ddf000071bf98ddf000071f2bcbe3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34020903601623) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 522963998) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0x7f2bc1f2bc7bdfc1bdfc00dfc001fc0007c7bf951bf9500f957bdef1bdef00def0006f0000f000080000300000), (unpackWindows 4 4 5 0xf701ef10000700000), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 3) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 3) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 3) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 3) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 3) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 3) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34020903601623) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 3) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 522963998) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 15014304817
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf80f330fc03233343cd3f34332
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 15023904817
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3ccc3f03ccf3efcf8cf300c8ccdf3340c100c3c30003433e
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 15030304817
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340c10f0400d03c3cf000c3c30fcc3ff0
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf80f330fc03233343cd3f34332
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 15033504817
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f3433e0037ff00307f3000c3c30f3c030d
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 15039904817
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f00c8ccd3f3433e0037ff00307f3000c3c30f3c030d
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 21379104997
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f0400d0c34ccc00c00f003300c1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf30cc833303ccc3f
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part102
