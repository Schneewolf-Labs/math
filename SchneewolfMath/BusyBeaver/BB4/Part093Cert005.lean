import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c608M : Machine 4 := unpackMachine4 24068640677
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0003c300f00cf0000c0c030303c0ccf0
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf0430c1033f0ccfc0030730c1
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c608tll c608tlr
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc03f00cfc03330cc3b330e000fc300e0f30b3cc2cc30b30020030830c20330b300e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 24071840677
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x23700a3e5048dc00cf94122f00a3e50400041232016e2400536f0000000320122f0033e505b890006dbc0008f85dad17890006dbc0008f82563000000001800000f824600002000058c0008f85dab17890014dbc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b8900147ef011b47c2f8d78900147ef00080019ebc046d1f0c5e000067c120c045d1f0be3c4b600029488bc028f84a23700a3e12804599f0c260000033e04b12d8000a1a011747c309804699f0c5e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656264962) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2947c0cf8028f019ef8240030000), (unpackWindows 8 3 5 0x237045e1b892f12011a022c0020000), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656264962) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 24075040677
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc083c1c008c020cf00fc00c00f000f00c1
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3333ccc03f3038f0e030b0c23308c33
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 24107040677
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc083c1300bc020cf00fc00c00f000f00c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f3cf80fe330bcc230f8333
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 24129440677
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0c233083330304c0200c003c0cf0f02
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 24449528677
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f03f40c100f403c00c0c3030f0c02
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 24449536677
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3c0f4c02c30ccc103070c1c0f0030c0c003c300403d
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 24449552677
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30cc03030ccc3c0f70c100f700100c003c0304c02
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 24449584677
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c03d00c003c0304c02
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 24551840677
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c300fb03ec30ccc103070c1c0f0030c0c003c3004c02
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 24705440677
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf0233080c30cf00c100c033000f0c02
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 24775840677
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc04c3010cc040301303f0c001c0c0400fc000f3003cc03c00030c00c000f0303c300fc
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3030c003f0030c300ecc03b00c3ccf04c3c10cf0403c1c0304c0c1c0f043002
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 24811040677
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfef0083c13008c3e0c040fc0ff03f000c00f000f00c1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0c33ffbffe0f0fc3f
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 25031840677
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03830023c00b00c1f000400c1f030730fccc0f030fcc00f00030c00c0003c0c0f3f0fc
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ff003ff00ff0c0fc003fc00ff303f3cfcf03f3f0fcfc0f3003cf00f300fcff3f3
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 25089448677
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c303000f00c1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3f034c0203cccf3
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 25089456677
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33cc0f3c3cfcf3f0370c1303700100c003c0304c02
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 25089464677
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370c13307cc1c0f3c0100c303000f00c1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03ff0cc0f3c008c0230cf0f3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 25089472677
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f0c01
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3f034c02c0cf0f3
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 25089536677
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3f0f4c0203cccf3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 25089552677
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3f0f4c02f0cf0f3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 25159840677
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33cc0f3c3cfcf3303b0c1300b00100c003c0307c0e
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 25191840677
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f330fbc3e03cccf3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 25348640677
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f003cf30020c33830f303f0403fc00304003c000c003f0300f03002
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 25358240677
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f0c33800f30c3cc00c103f04003c000c003f000ff03002
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 25380640677
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x899b971aac9d6ee5c6ab08998006aac9d6e003aab2f5b800eaac00080001230002196d48c00000000600000196d180000115b4600002456d48c
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7a800073a4cea072ef1933a800071a0112032e6d8044ae2b9b60000000c8040002da3201226715c6ab275bc571aacbd6f15c6ab00448000302
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254437485228) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x899800e5d79d6e003975c00245715a70112072e33c044ae2b8cf0000b8ada4c00200065a74ceab8aef1ab7aae2bbc60000032da4c00239715a7
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadeab8ae37d33a81cb8dfadea072e37d33aae2b8df226715c575e75bc5715d72266e5c575e75bb9715d7bd6ee5c575ef5bc5715d7
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254377309655) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987822726086) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22b8b971001d15b4cb6ae2b0396032c0030000), (unpackWindows 8 3 5 0xbd6f3adeb7aa675226602240020000), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254437485228) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254377309655) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987822726086) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 25387040677
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f8c3e300bc02f0f83fc030403c00c03f003f03c1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3fff80f300fc0ff
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 25390240677
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03043c13008cfcf3f003c00c03f003f03fc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcc03f3ffbc3303cfc3f
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 25415840677
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030403c13000400c1c030400fcc03f0003c000c30030c00f0c0fc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00fc00f3c03ccc0f30c008300e30f0433c1ccf07300e
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 25451040677
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfef008c3ef0f80c10f040fc00c003c0ff0c02
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3fff80f300fc0ff
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 542584677
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c00e00c8c32c0380c10337c3000c0c3000f0ccd
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 446584677
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3000f033c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330ccf2f334c32f0cbcf2
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 510584677
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dc30430dcc34c3c00c3c3000f00c1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c3cb03e330fc323337ccd30c80f2
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 574584677
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3430320030430cd00f3433f00ffc030f0000c0f0300f3c0003c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0c0ffe0c30c0cc3003f80cfe03cc8c03e00cf803fe
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 20494592677
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc00ff0c0c830cd00f3430ce00304003c00ff030f0000c0f03000fc00fc1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 24705792677
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3000f033c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30ccf2f334c32f0cbcf2
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1808677
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf230c8ccdf337c32fcf033c3cf003c00c3c30f0f00c1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1816677
noncomputable def c644tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x626201c9ea2298800048c001801c9ea0002000048c0000000060089380001808a4e0000601898800048c
noncomputable def c644tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x626201c92f2298c9f27a8001801c92f000649f27a800192549ea1898c9527a88a632549ea1898c9f27a8
noncomputable def c644tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399084968) c644tlll c644tllr
noncomputable def c644tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3929846298c9f24bc0000000c80400649f24bc001925492f1898c9524bc8a6325492f1898c9f24bc
noncomputable def c644tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1927c9495898c9525258a63254949629880725254c52000e4740020072525626201c94940064952525
noncomputable def c644tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843357) c644tlrl c644tlrr
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399084220) c644tll c644tlr
noncomputable def c644trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c52392a5140003e4f6310312392a5140000e4f6318a6327c94940002a4a6310000f9298c40002a4f631
noncomputable def c644trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x312f93e5140c4aa4f9454c52a93e5140c48e4f9454c52a92a5140c4be4a9454c52f92a5153148e4f945
noncomputable def c644trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52791912773) c644trll c644trlr
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c52f93e329314aa4f8ca0312f93e3293148e4f8ca4c52f92a3280c48e4f8ca0312a93e329314aa4a8ca4c52392a3280c4aa4a8ca4c52000e32804480003824c520000e080c480038ca0312392a3280c4be4a8ca
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311238322501) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690281387301) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x127ca4a900727c9ea93c727be4a549439280018000), (unpackWindows 8 3 5 0x8a62c4c40062629031202240020000), c644t⟩
theorem c644tlll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlll.values = true := by
  decide +kernel
theorem c644tllr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tllr.values = true := by
  decide +kernel
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399084968) c644tlll c644tllr (by decide +kernel) c644tlll_closed c644tllr_closed
theorem c644tlrl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlrl.values = true := by
  decide +kernel
theorem c644tlrr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlrr.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843357) c644tlrl c644tlrr (by decide +kernel) c644tlrl_closed c644tlrr_closed
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399084220) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trll.values = true := by
  decide +kernel
theorem c644trlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trlr.values = true := by
  decide +kernel
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52791912773) c644trll c644trlr (by decide +kernel) c644trll_closed c644trlr_closed
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311238322501) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690281387301) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 78624677
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc320c380c100c3c3000f0ccd
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 142624677
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403c0304cf000c0c30f0c0ff0
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c30e030cc3233343cd00c8332
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 206624677
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334003c0030400cd0c3c033f0000c030303c0c03ff0
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc300038030e0000c033203f3400320c0c80f32
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 398624677
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f00ffc3f3300c3c03cf000cc03330000c0f030fc0c0f330
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd033340cc10c334f0cd3ccf3f33c3c0f3f03c00cf000c1
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f20f3c8033203cc830f203f3430323f337fccd00f37f032
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330fc0c30330cccc3fcc3800c300c38330e3cc38c0c3
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 462624677
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330103040fc300430103c003c00c3030f0c303c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30ecc3b0033334c3233043c1cf04c0e
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 590624677
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd0c3343ccd030f0fff0000f000c13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30030c030303c0c0cc30000c030e03c3833320c0c83c320fcc80c03
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 718624677
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff0e03cf30ef0c830e3c3bccdc304ccd30f0030f0c003c0304c32
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 782624677
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c3030f0c303c
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf30e00cf00e3334c32003830e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 846624677
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f3303830ecc3b0c1333403c00c3c300304c32
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1102624677
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30703c00c3c3000f00fc
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf30ec0ccc0ecf04ccd30c830e
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1166624677
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80c13337ccdf0f0cfc00c3c3000f3cfc
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033ffcbc0ef3c83f23fc830e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1230624677
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330c830e03cc0c100c3c3000f0ccd
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 222624677
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0303cc8030e0c0c803cd03f340332003043ff0000f030f0000c0f0300cfc030cd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 414624677
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e0300c33320fcc8030e0ff3430320c3343ccd0cf343c32
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 478624677
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c3c3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c030ccc83f3200c383fcd0c0c83ccd0030430cd0cf343c32
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 542624677
noncomputable def c660tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0f3303fcc03c30000c030303c0c0fc30
noncomputable def c660tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0fff0000f0f3f00f3c0fcf00cfc03ff0
noncomputable def c660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c660tll c660tlr
noncomputable def c660trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc80fcd0ff3403cd0033430cd0f33433cd
noncomputable def c660trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c380f320f0c803320ccc83f32
noncomputable def c660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c660trl c660trr
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c660t⟩
theorem c660tll_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tll.values = true := by
  decide +kernel
theorem c660tlr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tlr.values = true := by
  decide +kernel
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c660tll c660tlr (by decide +kernel) c660tll_closed c660tlr_closed
theorem c660trl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660trl.values = true := by
  decide +kernel
theorem c660trr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660trr.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c660trl c660trr (by decide +kernel) c660trl_closed c660trr_closed
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 606624677
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f000c13cfc0fff0000f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30300c3f3200c380f0e0c0c83c320f33433cd0ff343332
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 734624677
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cfc03ff0000f030f0000c0f0300ccc03cf0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc0f3200c3830320333403cd03f340332
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 862624677
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e03c3833320ff3430320fcc830cd000f000c13cfc000303c0c0f0f03ffc033cd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1118624677
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e030cc33320fcc8030e0ff3430320c3343ccd0cf343c32
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1246624677
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334003c3cfc0fff0030f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff303c380c33003cc33320fcc830320cf343fcd0f0c8030e
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 110624677
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e330cccd30c833ec0f00c100c3c3000f30c1
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 174624677
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33334c320cf80c100c3c3000f300d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 430624677
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3cf3f3c0307c3c00c3c3000f033c
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330fcf230cbc3233c833e
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 750624677
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cfbc320cfbf3ef3340c1333403c00c3c30f0f0c32
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 814624677
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c3030f0c3c01
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcfbc33f0f833ef334c3230fb33e
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 878624677
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3e30c8ccdf33403c00c3c300307c32
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 190624677
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343ff0000f000c10c3c03cf0000c0f0300ccc033f0
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300cc80f3200cf830320333403cd03f340c32
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 254624677
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c303200cf800c1000c0f030000f030cd
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 574624677
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0f3200cf8303200f340fcd00cc800c10ffc0003c0f3c000303c0c030f00cfc030cd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 638624677
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334003c3cfc0fff0030f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc303cf800030300c33320fcc830320cf343fcd0f0c8033e
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 830624677
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0c0343c0d030f0fff0000f000c13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cf300cf8003e030f80f3e0ccc830320f0c833cd0c3343ccd0ff343f32
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1278624677
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc033e033cc03f30030430cd000c0f030000f03032
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1285032677
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30703c03f00f000c3030f0c003c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0e0c3cccd33043c1cf04c32
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1288232677
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303830f33343c1cf04c3203040fcc0040f000c3c3000f30c1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1301032677
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c3c3c13334c3200f00fc00c3c3003c00c1
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1310632677
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3334c3230380fc03040f000c3c3000f03c1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1317032677
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0c3c3c13334c3200f00fc00c3c3003c00c1
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1320232677
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13307c0103f30fc03070f000f3c3000c303003c303c
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f30f830fcc3cccdf334fc10f073c1ff04c32
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1323432677
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070fc03070c1c3c003c00c3c3003c00fc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30cbc32ff04ccdf334c3e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1333032677
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0c3c3c13334c3200f00fc00c3c3003c00c1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1339432677
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04cfc0ff0ffc0fc003c00c3c3003c00fc
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c3fcfe0ff8ffef0f80fe30c83f230f8cfe
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1342632677
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf3334c3230f80fc03040f000c3c3000f03c1
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 2561832677
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f3334c3200f0030f0c00c1
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3841832677
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0f2f0c80f20c3fccdc304ccd30f0030f0c003c0304c32
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 5185832677
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc32030c0c100c3c3000f0ccd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 5249832677
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30c3cccd30c800300040c100c3c3000f000d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 5505832677
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x63aaeaa86266eabaaa0002006eaa8626601baaa2699806eaa800080001231899800048c0000000060089380001809a4e0000602699800048c
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334800381d000157558c4000000320100003755844044800381d0018eab9351899baae4d4001801b9351899806e4d49a6601b9352699baae4d4
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652606491304) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4d5d59ba4cd357566e933480039ba031237566e93348dd59ba01120000e0933480003824cd237561340c4d5d584d4cd357561340c480039ba
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc555d57434cd55755d0d335000374303143755d0d3350dd57436266eac149e699bab0527626601c149e69980705270018eac149c0450003743
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537330983) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52762073165) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aea8dd5755c01b80018000), (unpackWindows 8 3 5 0x9a66c4cc0062669031202240020000), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652606491304) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537330983) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52762073165) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 5633832677
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0f3c0003c003043f30000c0f0300ccc030f0
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f03c0c00c30330c033200f343032030c80303
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 5825832677
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0f3f0c80f30c3fccdc304ccd30f0030f0c003c0304c32
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 5889832677
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c3030f0c303c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3c0f33334c3200cc00f
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 7681832677
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0000f0f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3c320ccc83f320cf343fcd0030430cd0f3343032
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 8961832677
noncomputable def c697tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e01c26a1e97800048c001801c26a0002000048c0000000060089380001807a4e0000601897800048c
noncomputable def c697tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e01c1331e97c2709a8001801c133000642709a8001905426a1897c1509a87a5f05426a1897c2709a8
noncomputable def c697tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252734888) c697tlll c697tllr
noncomputable def c697tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3829845e97c2704cc0000000c80400642704cc00190541331897c1504cc7a5f0541331897c2704cc
noncomputable def c697tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bd2382a0f40004e136310312382a0f40000e136314bd2000e0740002a0a631000138298c40002a13631
noncomputable def c697tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843101) c697tlrl c697tlrr
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252733644) c697tll c697tlr
noncomputable def c697trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x313384e0f40c4aa1383d4bd2a84e0f40c48e1383d4bd2a82a0f40c4ce0a83d4bd3382a0f52f48e1383d
noncomputable def c697trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bd2a829f092f48e0a7c20312a829f092f480037c201120000e092f480003820312000df080c48e0a7c2
noncomputable def c697trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302664919101) c697trll c697trlr
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7a5f09c149c0064270527625f09c149d897c1505277a5e01c149c00641505277a5f054149c00200705270313384df092f4ce137c20312a84df092f4ce0a7c20312384df092f48e137c24bd2a84df098978070527
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52829398978) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52791650365) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1384d5098e1384e105400384e0a541438280018000), (unpackWindows 8 3 5 0x7a5ec4bc00625e9031202240020000), c697t⟩
theorem c697tlll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlll.values = true := by
  decide +kernel
theorem c697tllr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tllr.values = true := by
  decide +kernel
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252734888) c697tlll c697tllr (by decide +kernel) c697tlll_closed c697tllr_closed
theorem c697tlrl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlrl.values = true := by
  decide +kernel
theorem c697tlrr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlrr.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843101) c697tlrl c697tlrr (by decide +kernel) c697tlrl_closed c697tlrr_closed
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252733644) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trll.values = true := by
  decide +kernel
theorem c697trlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trlr.values = true := by
  decide +kernel
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302664919101) c697trll c697trlr (by decide +kernel) c697trll_closed c697trlr_closed
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52829398978) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52791650365) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 10497832677
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400c1003343330000c030303c0c0003c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cc30003c0303000c83032030c800c3
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 10625832677
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00c3c3cfc0f0f03f3c0fff00fcc033303ccc00c30000c0f0303f0c0ff30
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3f320f0c8333200c0c3fcd0c0c83ccd0c3340ccd0cf340c32
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 10753832677
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30300c3c0ccd0c0c80c32000f000c1000c0f0300ccc030cd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 10817832677
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f000c13ffc0fcf03cfc0003c3fcc0f3300fcc0fc30000c0f0300ccc0f0f0
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f0300c3f320000c03030f0c83032030c833cd033343ccd0ff343332
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 10945832677
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cfc03ff0000f030f0000c0f0300ccc03cf0
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c033303ccc30320333403cd03f340c32
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 11457832677
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc030f033cc0c3200ccc03f30333400c10c3343330000c0f030000f03032
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 11585832677
noncomputable def c704tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x642f0ba87a730bc2ea00060070ba87a7201c2ea289c8070ba800080001231e97800048c0000000060089380001807a4e0000602897800048c
noncomputable def c704tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a5e01c13700064952ba87a73254aea289cc952ba80019054aea1e9cc152ba800192bc2ea1e9ccaf0ba8a2732bc2ea289cc152ba8
noncomputable def c704tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2790859410344) c704tlll c704tllr
noncomputable def c704tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29054937000a4af04dc7a5f0549372897c1524dc00290bc1371e97caf04dc002801c1371e97c2f04dca25f0bc1372897caf04dc
noncomputable def c704tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x512385e1940005e17a310000a95e8c52f48e178650112000e0752f4800381da25f254937000a49524dc0000000c8040000e17a31
noncomputable def c704tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102329156828) c704tlrl c704tlrr
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2789447501020) c704tll c704tlr
noncomputable def c704trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bd3785df0814480037c24bd2385df081448e177c201120000e092f480003820513785e1952f4aa578650512a95e1952f480037c2
noncomputable def c704trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x801c149d2f4aa4acca0512a92b3280000e0a6130512382b3292f4de0acca4bd2a95df08144aa577c24bd2382b328144de0acca
noncomputable def c704trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87205967810) c704trll c704trlr
noncomputable def c704trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29054949c00a4af05277a5f054949e897c15252700290bc149de97caf0527a25e01c149de97c2f0527a25f0bc149e897caf0527
noncomputable def c704trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa92994d2f4aa4a93f0512a92a4fc0005e0a6530512382a4fd2f4de0a93fa25f254949c00a49525274bd2382a4fc144de0a93f
noncomputable def c704trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102329156903) c704trrl c704trrr
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252733735) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302681712741) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2a57bc2e385e4a9415295e10bc00382a4abc1438280018000), (unpackWindows 8 3 5 0x2944bde9782894bd202240020000), c704t⟩
theorem c704tlll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlll.values = true := by
  decide +kernel
theorem c704tllr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tllr.values = true := by
  decide +kernel
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2790859410344) c704tlll c704tllr (by decide +kernel) c704tlll_closed c704tllr_closed
theorem c704tlrl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlrl.values = true := by
  decide +kernel
theorem c704tlrr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlrr.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102329156828) c704tlrl c704tlrr (by decide +kernel) c704tlrl_closed c704tlrr_closed
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2789447501020) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trll.values = true := by
  decide +kernel
theorem c704trlr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trlr.values = true := by
  decide +kernel
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87205967810) c704trll c704trlr (by decide +kernel) c704trll_closed c704trlr_closed
theorem c704trrl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trrl.values = true := by
  decide +kernel
theorem c704trrr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trrr.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102329156903) c704trrl c704trrr (by decide +kernel) c704trrl_closed c704trrr_closed
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252733735) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302681712741) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 11905832677
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c33320fcc80c030ff3430320c3343ccd0cf343c32
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
