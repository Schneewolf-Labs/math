import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c576M : Machine 4 := unpackMachine4 8491047297
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f1c03c433f1cc0c7f00c0c0c400f1cc033c00c0c033000c000c0000c30030f00c
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fbc0fe003fb303efc0fb00fef0f0b03c230f0bf002fcfc4f00200f08303e
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff80033cfffbcffe0fff8fffec3ffbf3fe03ffb33fefc3f833fe3cff8cffe
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0c03cff33ffccf300f0fccccf33f3ccc0f33300cfc033c3ccf3f33
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 8491047337
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4ff1f00bc0c00c000c30300f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c333303cffe33fbcfe0ffbffe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8491047377
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c200f8c023fc4002f008c3103c4c0c00c000cf030cf1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cc333003c3fe3ff8cfef0f80fef3fbffe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8491047397
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230f8cf13fc7c02f030c3100c000c30300f1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330ccc00f0ff8ffe03f8cfef3fbffe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8491047457
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f080f133c4ff1f0f0c3100c003c30f3c31
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fffe0cccc0ff3f83fef0f80fe33f8ffe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 8491047477
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08ff1300bc02f0f00f100c003c30f0cf1
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccc00f303cffe33fbcfe0ffbffe
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8491047497
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf13fc7c02f0f3c3100c003c30f00f1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc330cccc0f3ffbffe33fbcfe0ff8c33
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 8491047537
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff0c3cf0f03f000c00f000f00fc
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fffe0ff8ffe0ccfc3e33fbc020fc4ff10f0bcfe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 8491047577
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08ff1f0080c2f0f00f100c003c30f0cf1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fffe0cccc0ff3f83fef0f80fe33f8ffe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14891079217
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1c03c433f1ccfc7f030000c03030cc0c000f1
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03e00f0b03c2f0f0bf0cdc0337c0cd3c337f002
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffec3ffbcffe3fffbf3fefc3f833feccff80ffe
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03fc00ffc03f3c0ffff33c3ccfcf333fccc003f
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14891159217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233f7cfdf008cf100c3c3003c4ff1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330fcffe33fbcfe0ffbffe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 18731047217
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc020f08cf100c3c3103c4ff1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330ffffef3f83fe3ffbc33
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21291047237
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc330f0cc33c33c00c03c33cf0cc3fc303f003fc00cf0000c3003000fc0c00c
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff10ffc40ff100fc433f133fc400f1303c4fccc033303cccff333c0f1
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fbfcfe3c3fbf03effcfbf0fe3ff080fc20ff08f3c200f0833c2fcf0bffc2
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3c0fff03f0fcfcfffeffff80ffe3cffbf3fe0fff80f33
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcf0fc300), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21291047337
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0233c4ff1f3300cc33300f13c33c0c0c3000c00c03303033f0c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f0cccffefff8c3ff3fbf3e33fbfc2f3083c2f0f83fe
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 21291047377
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c4f3103c4ccc00c00f00333ccc
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0bcc20f0bf023fc7c020c08cc2
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff80330ccfc3f
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 21291047397
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc20f0bc020fc4ff1fc0bccc03c40cc00c00f03330cf1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f0cccc3f0cfc3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 21291047477
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4ff1f00bcfc00c00fc33f00f1
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff833330fc3fef0f8cfef3f8ffe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 21291047497
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4ff1f00bcfc00c00fc33f00f1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330fcffe33fbcfe0ffbffe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 21291047537
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff833333fbcfef0083c2f0f83fe
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 21291047577
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c4ff1f00bcfc00c00fc33f00f1
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330fcffe33fbcfe0ffbffe
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2094247277
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f1c3333cc30c43f0cfc00f000c3030c3c300c
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0803e0f0b3c23f08ff1ffc43f133c7cf1cfc4002
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf33300cf03330cf3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffcccc0ff03cf0f
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2094247297
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0300ccc3303f0cfc00f000c3030c3c000c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08ff1ffc43c2f3c43f103c70f133c73f1
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccc0330ccf333cff8ffe03fb0fe0ffbffe
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303c30fcc3c0cf
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 2094247477
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c703cc3f33fcc3c03f000c303003c33f0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff08c020f0b3c2cfc4ff133c7cf10fc7ff1
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333cff8ffe33fbcfe0ffbffe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0fc03fc0f0c3ff0f
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 2094247497
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c703cc3f33fcc3c03f000c303003c33f0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bff10f0b3c20fc73f1c3c4cf1f3c4ff1
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cff8ffe33fbcfe0ffbffe
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f303fc0f0c3ff0f
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 3374295217
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034cf13fc4f3000c0c300cc00f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c333333c3c203370cdcf343fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 3374375217
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc4ff000c0cf00fc00f1
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c333333c3c2c3f43fdcff43fe
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4654247217
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f3c4ff1ffc70f100c3c3103c4cf1
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfec0fb0fe33f8fc2c3083c2cf0bfc2
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33cff8ffefffbc33
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 5934247217
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c2c0f0b33f13cfc7f3f1003c700f1000c03031cc0c433f1
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffb0ffe33ffbcffe303fbc0fef0f0800fec03f80ffe
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccccf33f3ccc3f33300cc0f333fffbfffe000cf0f33
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcc03cc0cfffccf000f0c03fc0cf
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212990) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212990) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 14894247337
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33333fc3c233c4ff10ffbfccfc33cccf0300300030c0c3c300f1
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 14894247537
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33333fc3c233c43f13fc43fe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 14894247597
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f083fe0ccc0f133c7cfc00c3c3cfff0ff1
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 17454247217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83c2f0f8cfe33c4ff100c3c3103c7c02
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffffbc330ccfc3f
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 18734247217
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff0cc33333ffcfe0f08cfe33c4030f0c40f13fc43fe
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 21294247277
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf8c03e003c433f100f0803cc03f3030cc000c000cccc330f031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0cffc0f330c0fcf03f03ff830330c3fb30fe00ffb3033
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 21294247477
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc3e03c4cf13fc4ffcfff3cfc00c0cfc0ff3c31
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8333
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 830255237
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d6a36df1b40048cb7c6d026a36df1b5388806dbb900120196e6712900036a9ae2201b6ee6b5c006d95c0270019657135c006d95c4e24000e450000000018094940000603129000050cae24000e4d00000003281
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6adbeeb8c09ab6fbae34d6adbeeb8eb5c0dae8cb027036ba32d35c0dae8cb0012dbeeb8c0000ca64834e2401b5d2ab89006d74a4d7036df7180000065302000032df69809c0db7dc6ad7036df71800016fb483
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979245292653) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6db8cb700da01940018000), (unpackWindows 11 3 5 0x15ae135c0138ad6a9ad409ad7124e2589480048000), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979245292653) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 830255277
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c730f1cc0c4cfccf3f3000f130f30c0ccf0330c00c000c0c030f0033c3cc
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff370002cff37f3cd0ff34ffcdccf37f0cd0cf3730cd0ffc7300d3c334f3cd
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccc0f3300cc0ffec3ffbc03330ff803fec0ff8c0fec00fb00fef03fbc3fe
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffccf3f3fcfcc33f330fcfc3f3ccfcc0ff3
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 830255337
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0c3330cc33000c00c0c303cc300c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f083fe0cccccd33c4ff10334fcd
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 830255357
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc70cc00c300ccc333cc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe0ccc3c23fc4ccd3f340fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 830255437
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2640195f11ef6000058c93de000163132780037947bd600006018c6000058c000000006018c580001807b160000601ec6000058c
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x58d520c0000065302000032c6a980000ca64837bd8000d8b64f7800362d001201962658c6000362d7b18000d8b40048cb1955
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x196201940018000), (unpackWindows 8 3 5 0x264993e4f7bdec7b18c6300048000), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 830255457
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffccc0c4c3fcf0ff0cffcf00f0c0fc000c0c030300f3c0fc
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf34f0cdfc33433cd0ffc7300d0c3c730f10cfc730cd
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ff8c0fef03f803fe3ff37ffcdfcf343fcdcff3403c2
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff33cfcff3f303ccc33f3ccfcc0ff3
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 830255537
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f083fe0ccc3cd0fc4ff13334fcd
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 830255557
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcc3c23334fcd0ff80f133c70fc00c303ccff0ff1
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 830263217
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c68001593409a000564d4c68001593534880059b9001201966668c880059b98d2200166e534600036154d18000185634600006150000000ca04000000018063140000a068c60000281a31800014363460003615
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23188cb3a5d026232ce9753188cb3a5d8d2202ce97691880b3a5d4d2202ce9740048cb3a5d4c6202ce97400480b3a5d026202ce97631a006564d0268019593531a006564da468019593631880b3a5d
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824477890125) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d1802ba2cc0000ca6483000059dd20e31a00b3bc6026802cef1931a00b3bc6a46802cef1934600b3bc64d180015cca3460005732000032cee993488cb3a5d8d2232ce9740000065302a3180015caa34600b3bc6
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x234896778d3a46259de34d34896778d34c6259de34c00496778d3026259de34e31896778d38c6859de2cc09a16778b34c6859de2ce31a00ae8b3026802ba2cd31a00ae8b3a46802ba2ce91a16778b3
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423972882611) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824088533597) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x65980b300ca00140018000), (unpackWindows 15 3 5 0x148d231a263402691a45348d2318c6298c4098c68c4d1946300048000), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824477890125) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423972882611) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824088533597) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 8510279217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc40cd33340f100c0c303cc0cf1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30fc33c00f0ff83330fcf00f
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 21310279217
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13fc4ccd3fc00f100c0cf00fc0cf1
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f30f083fe0ccf03f
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 830335337
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf333c0c00c000c3030f0c
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe0cccffd33c4ff133f43c2
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 830335537
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe0cccffd0fc4ff133f43c2
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 830375437
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe0cccffd3fc4cfdf3f43c2
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 5956647457
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0338f3c20033833c2c0f08c3c2ccf0b00f1cc0c400f1300f00030000f3003c0c0c403c2
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f33c3c3f0f03c3f03f330fcf0f0fcfccccf330fccc0f330c33b30cec3ccc03f3
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 5959855217
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303c3c33c20c3380f33303c4c00d000c30030003c403c2
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 5959895217
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cdc3c73f1c037031ccc433000c0c303cc00f1
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc30f3f3833303ccc0e3c383c2cf34cc23f08cce
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 5959975217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f1c0f70fd3fc303100c0cf00fc00f1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33303cc3f33038cce33083c23f08fce
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 5988647237
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c400f1c03c4c0f1f0030f00c000c30030f00c0f0cc
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30feccf08f3c2fcf0bc3c200f0b03c230f0833c2
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3f33cfcccff33c3ccccf330cffb33fe03ccfcf33
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0ff3c3c3f0fcfc3f0f0f30fcfc3f303c3ccf0f
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 5988647277
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0083002cc00b00f1000c0f00c003c7c002
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30fecc3fb33c2c0f0bc3c20cf0bf3c2
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fccff3300fcf0f33f00ccf03303ccfcf33
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3f0f0ff3c3cf00f0003f000ff003c0f0f
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 5988647297
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c3fb30feccf0bc3c20cf0bf3c200f083002cc00800f1000c0f00cc03c703c2
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0fc3c3fcf0ff003c000fc003c0f0fc0fccff3300fcf0f33f00cc0f33f3ccfc3f3
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 5988647337
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303c3c33c20c3f80f333c03000f1000c0000c0c03003c2
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 5988647397
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0b300200f0b00f1000c0f00c003c43002
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00cc30fe0cf0b33c23cf0b30fe
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03f330fcf3f33c3ccccf330fccc03f3
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3ccf0f0fc3c0f0f3003c300fcc03f0f0f
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 5988647457
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303c3ff0fe0c3f8f0fe03ccc00f100f0bf03c000c0f03cfc0c433c2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 5988647477
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30fecc3fb33c2f0f0833c2fcf0803c2cc00bf002c03c400303c0f000f10c00b03c2
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3f0f0ff3c3cf00fc003fc00f03c3fc3f300fcf03f3f3ccfc03303ccf0f333fccc000f
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 5988647497
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c2cc00bf00200f0b00f1000c0f03c003c43002
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc0033c00cc30fe0cf0b33c2fcf0b30fe
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00fcf03f3f0fccff3303ccf0f33f3ccfff33
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3fcf0f3fc3c0f0ff003cf00ffc03f0f0f
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 5988647537
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff000f13cff00ffc0fff0f0fc00ff0f03c000c00ff00c3f033fc
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303c3c3ffe03ccc03f30ff0830fe00f0833c203f0833fe
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 5988647577
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0c3f80f3300fcc03c2000c0f03c003c433c2
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 5988647597
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc0033c00cc30feccf08f3c2cc3f8c3c200f0b03c2c03c400303c0f000f10c00833c2
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33f3f0f0c33ccf0f03c3f0f0f0fc3f000f30fcc000f00fcccf330fccf3f33c0fccc00f
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 14913455297
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000c30300ccf3c0ff000c0c3033c3ff0
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd03c70f10f333cc3f300cd
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc333cf08fc2330bcc20f0bfc2
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff33f00ff03f0cfcf3f
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 14913455497
noncomputable def c641tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f303cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c641tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc3c4ccdcff3ffc03c7ccd
noncomputable def c641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c641tll c641tlr
noncomputable def c641trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cccc33f0cc333cf08fc2330bcc20f0bfc2
noncomputable def c641trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c641trl c641trr
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tll_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tll.values = true := by
  decide +kernel
theorem c641tlr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tlr.values = true := by
  decide +kernel
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c641tll c641tlr (by decide +kernel) c641tll_closed c641tlr_closed
theorem c641trl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641trl.values = true := by
  decide +kernel
theorem c641trr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641trr.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c641trl c641trr (by decide +kernel) c641trl_closed c641trr_closed
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 14913479237
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f00ffc33c203f3403c203ccc30cc003c433f0000c3003030030c0f1
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 14913479257
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020f373cd3f340cd03c70f1c0370cd
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300cc333ccccfc2f3083c2cf0bfc2
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcf3fc0fc33fccfc0ff
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 14913479297
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308fcd30083cdc3c40cdc3373cd
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccffc20f0b3c23f0b033
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcf3fc0fc33fccfc0ff
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 14913479457
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c430fccc3f000f10cfc333f0000c03030cc0c3f3f0
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2f3f34ffcdcc0080fcd0033700cdf03370fcd
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303ccf0f33f3ccff3c2f0f0833c2ccf0bc033
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff3fcfc03ffc0fff0f3fc00ffc03f03cffcf3f
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 14913479497
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc30f3c3c33f3cf03fc3c3000c0c3033c3ff0
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdf0083cdcf34fcdc334ccd03c70f10337ccd
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fccccf33fccffc2f0cf3c2f3083c23f08333
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ff3cfff3ff0fc33fccfc0ff
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 14913535237
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000cc030ff000c0cf0f3c3ff0
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf08cc2cff4ffdfff7cc2
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 14913535297
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdff300f1c3c70fd
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff0b0330ccf3c2330bcc20f08fc2
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffccc03fc0ff33f
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 14913535497
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3ff3ffc03c7c3c33f0cf000c3c303fc3cfc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcc3ff0fc33f3f0bc33f008cc20f08333
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 14926343217
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c7cf000c0c3033c0ff0
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bfc2333b3c2330bcc20f08fc2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03fccccf33fccc33f
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 14958343217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f8333f0fcfc2fff4cc20f08cfe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 14913559237
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff7c0f1fc33000f103ff7f3f0f003033f0000c300303cfc0f0cc
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff3fcffff3f0cffc0f3303cfcf3c200f0833c2fcf083f3f
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 14913559257
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b3fd3ff7ffd33f7cfdc3c703dc3f43fd
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333f0bfc2f3083c2cf08c33
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3ff0fc33fccfff3f
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 14913559297
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3033c0c3333cf03fc3c3000c0c3033c3ff0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30083fdcff4ffdc3f4cfd03c70f103f7cfd
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fccccf33fccffc2c0cf3c2f3083c23f08333
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff3cfff3ff0fc33fccff0ff
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 14913559337
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0cf03fc0c0c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ccc33f33fc3c203c43fd3308fc2
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 14913559457
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdfc0f4f0fdfc3f4f0fc000c3f0300cfc000f1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03f03cfc0f3300f0833c2fc0ccf03f
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 14913559497
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff7c0203c4cfdf3f7c3cf3f0cf000c3c303fc3ffc
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc33f33ffcff0cccc3f0f08fc2f0cfc3f
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 14913559537
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ccc33f33fc3c20fc43fd3308fc2
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 14923199217
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcb1cdd729800473755570011cddad5c004737400b80658c8000000006014cb80008c8abae00023200000003281
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x555c000151aaea800091a001201964692e50003616ab940000c080000065302729800014394ca800091a
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427271320322) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca60006aab0000329920c0001639483000032cae9eb5a8011766025c0195519caa8011766556a0045d980048cb1766
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad5c004af5dca60012bd7555c004af5d55a8239abbad5c001aaad2e50239ab372aa08e6aeeb5a8239abb
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466462923435) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2978291385670) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xcb1002201940018000), (unpackWindows 10 3 5 0x2b5aaab572ab5ab9557012e729897280048000), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427271320322) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466462923435) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2978291385670) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
