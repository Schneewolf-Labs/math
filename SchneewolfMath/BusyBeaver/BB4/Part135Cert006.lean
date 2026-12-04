import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1089M : Machine 4 := unpackMachine4 2753835297
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3343cdcf3400d03070c10f040cd
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c83f2cfc8f32c0c8332ccc80f2
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f0c0f3033c0c30f
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4033835297
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8c3cdc00c803cd0033700cdc0f3400c10c33330cccc3c000300c0c030f00c03300c1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c3f03cfc0f0f0330c0c0f0333c0c030330fc8c00300fc8c332003cb00f2c0fcb0303
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 5313835297
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30430cccc33330f0000c030300c3c0300c
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80032c00cb03cd0033700cd00f34c3cd
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000cc3f2c000c03f230cc800f2c03cb03f2
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c3f03cfc0f0f03c0c0cc30303c0ccf03
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 7873835297
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0c033300c0c33030f0000c03030cc0c330f0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332c0f34c3cdc00c8c0cdc030400cdc033403cd
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c0fc8c3f23000cc0f230cc800f2c03c803f2
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f33c0c3f03cfc0c0f0330c0c3303ccc0f0f03
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 11713835297
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0c33330cc0c3c330f0000c03030cc0c0300c
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccb0032300c8033200f3703cd0033700cd30334c3cd
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0030c00f300300fcb03f2003cb00f2303c8c3f2
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f33c0c3f03cfc0c0f0330c0c3303ccc0f0f03
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 14273835297
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cd03070c1c334cccffc0c0cf3c003030c0cf03fc0fcc
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fcc0cf030cff0030fcb3f203c8332ccc8f32c3c8303
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 16833835297
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030400cd0c33330cc0030730f00c030f030000c030300c3c0f00c
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccbc332cc0c80332c0cc8c3cdf0f3403cd0c33730cdc0f370032
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3033000fc00300c0f03f230fcb30f2c03c830f200fcbc3f2
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cffc33f300fc033fc0cfc3f03cfc0ccf0303c0f0f03f3c0cff03
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 18113835297
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0c33330cc0c3c330f0000c03030cc0c0300c
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33230f370032300c803cd0033700cd3033703cd
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc3f23000f3003303c803f230cc800f2c03cb03f2
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f33c0c3f03cfc0c0f0330c0c3303ccc0f0f03
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 20673835297
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00cc803f203c0c00c1000c030f00c33003cd
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 23233835297
noncomputable def c1098tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030430cccc33000c1cc3c0300c000c030300c3c0f00c
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc80332c0cc8c33230f37c3cdc033403cdc0f370032
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1098tll c1098tlr
noncomputable def c1098trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc3f23000fc00300fcb03f2c03c830f2cc3c8c3f2
noncomputable def c1098trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc3f03cfc0cff03c3c0ccf0330c0fc30303c0fcf03
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1098t⟩
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tll.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tlr.values = true := by
  decide +kernel
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trl.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trr.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 206635377
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320030400cd00f34300c000c030300c3c030cc
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c030303c0c030e003c803f2000380003
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 238635377
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200304c0cd00f37300c000c330300c3c030cc
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30cc0f330303c0c033e303c803f2300fb3003
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 7873835437
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f3c33f3c3c00f0c3c3cf0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0fc833203c83033f37ccd0f340cdfff00c13337fcd
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 9153835437
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfff00010307cfc3cf3f3c33f0ffc
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f37fcd00cbccdf0340cd33343cd
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0fc80030c0cc0f
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 20673835437
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0fc833203c83033f37ccd0f343c1fff00c13337fcd
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21953835437
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0c0f20fc833fff343cd3f34ccd03040cdf334332
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 2753835457
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f03c0c300f00cc803cd0c0c803f23c034c0010030430f0000c0f0300c3f030cd
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 14273835457
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc03f200f34033203c0c00c13c03430f0000c0f0300c3f030cd
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 20673835457
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f034f00d0f03403c10fff000c10c0340cfc003f030fc0cfc00030003c030f00ffc033fc
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0c3f0ccfc003f03fc80f030c0fc0f323ff3403323cf343f0d3c33403cd03f3403f2
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 2 3 2 0xc0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 232235477
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c033200fc8f03efc00400c1000c030f00c3f003cd
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 245035477
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300cc803f23c0f800c1000c030f00c3f003cd
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 251435477
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc803cd00cc803f20cff03ffc000c030f00c3f000c1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0303ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 2753835497
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c130f0cfc3ff3cf03fc3c3000c0c3033c3ff0
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cd0f073c1c034ccd
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f2300c0f2c3c83f2ccc8f3230cbc320ccbf32
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0ffc0fc0f0c0f3033c0c30f
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 4033835497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03cf30303c0c03f200ccbc0f23c00c03cd00307c0cdcc0f00030cc0c030f00c3f3c032
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 5313835497
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fc0c0f3303c0c3f030f0000c03030cc0c330f0
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032c0f37c3cdc00cbc0cdc030400cdc033403cd
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1113tll c1113tlr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00300fcb03f2f0fcb00f2c0ccbc332003cbc0f2
noncomputable def c1113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00fc3c0fcf033fc0cf30300c0f0303f0c0c0f03
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trl.values = true := by
  decide +kernel
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trr.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 7873835497
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033430fc00304303c000c330300c3c3303c
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cf30303c0c03f2f00c80332f03c8f003
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 9153835497
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec75a38008980035c40226c75971000380038900000000060168380001805ea600016317e98000eb0
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ad00000e08089800c72d9afc00769340003ad1a1d0000000c8066b40003a1d000001c687400031d6c21
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626047776244) c1115tll c1115tlr
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd4d60ed35ed135818ef5b44d60ed35ef5358074d2344d6000183d1358074d230010063ad3c0000e344039af4007674b5358000403001001c67480003ad83829afc00326ea6bd00039d20010eb467480005a34403
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3ac759d688071031c00300018000), (unpackWindows 9 3 5 0x4d7e9af4bd4c089ea6b44d735a00040000), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626047776244) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 11713835497
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32f00cbc0cd0030400cd00f34303ccc0f33030000c030300c3c030fc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300f3c03fc00f03c0c000f0c03cf00300c0c03f2003cbc0f20000cf303
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 14273835497
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdfff00c1c304ccd
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0f20fcb3f23ccbf32c0c8332ccc80f2
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcfff0fc33fcc0cf03fc0f33f
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 16833835497
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cbf032fc337c0cd3c33403cd0c3f3303cfc0f3f030000c330300c3c000c1
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f0ccfc0f033c0ff333f3cc0cf003fc00ff0f2f03c8f0f200fcbf303
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 18113835497
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03200307c0cd00f37303c000c330300c3c030fc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fff30303c0ff003f03c803f23c00cf303
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 20673835497
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f00cc803f203c0c00c1000c030f00c3f003cd
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 21953835497
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcf03f00cfc03f200f34033203c0c30cd003040cc10c3f000300c3c03cf00f3f03ccd
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 5313835597
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd33f0ffc0304ff000c0c3033c0c3c
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c00f033c3f200c833203c8003
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 18113835597
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332f03cbc0cd00f37c032cc0f030fc000c330300c3c000c1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf03ff03fc30fffcc0c0f033c00ff0033cc0f303f
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 1537835277
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00f0c000f03c0c033200c0c00c300f3400c10033430f0000c03030000300032
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1537835437
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c030303c0c03c300f3400c10033430f0000c03030000f00332
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1537835497
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc8c332c0f34c3cd00cc800c1c030730f0000c030f0000f003cd
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cf00f0f03c330f0f0f0333c0c3003c000cc00303c0c3f03
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 4101035217
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000380f0300f0c03cd000c030f0003040332
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 4104235217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d03343cd3fc000100c0c3033c00c1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c3003c0cf000c30300380ce0f380c3
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 4107435217
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c8ff000c0c3033c00c1
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c303383ce0c0c3c3
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 4110635217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c8ff000c0c3033c00c1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c30303383ce000c0c3
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 4117035217
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000380f0300f0c03cd000c030f0003040332
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 4120235217
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03c30003c0f030003803030030c00320033403cd0000400300c0c030f0003040332
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 4123435217
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c8ff000c0c3033c00c1
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c303383ce0c0c3c3
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 4126635217
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c8ff000c0c3033c00c1
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c30303383ce000c0c3
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 4133035217
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00f0c000f03c0c003e00c0c00c3000c800cd00f3430f0000c03030003040332
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 4136235217
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c003e03c0c03c30030403cd000c030f00c0040332
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 4142635217
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc8003e30f340332c0ccb00c100f3730f0000c030f00030703cd
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cf00f0f03c330f0f0f0333c0c3003c000cc00303c0c3f03
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 4149035217
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340c10f040cd33c03f000c0c3003c0ff0
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c3003c0cf0ff83030cc803e03f80c3
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 4152235217
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f040cd0f34ff000c0c3033c00c1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c30300f80fe0ff80c3
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 4158635217
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c8ff000c0c3033c00c1
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c303f83fe0c0c3c3
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14337835277
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c03000c1c030430f0000c03030cc0c330f0
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0cc8c3cd3033403cdc0f34c032
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccf030fc0c0f03c0c0cc3030cc0f0f03
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003fcc3c33030c03c3c0f0c003f
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 15627435217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34300d003343001000c030300c3c000c1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc03c3000fc0f0300cc8000e00c0c00c3
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 16910635217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc8300e30f340332c0ccb00c100f3730f0000c030f00030703cd
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0cc3c3c3c0ccf03c000cc00303c0c3f03
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 16920235217
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3003fc300e0000c0f030003403cd000c030f0003040332
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 16936235217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc303e03c0c03c30030403cd000c030f03c0040332
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 16942635217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc8303ef0f340332c0ccb00c100f3730f0000c030f00030703cd
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00f0f03c3f0f0f0f03f3c0cf003c000fc00303c0cff03
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 16958635217
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f80f0300f0c03cd000c030f0003040332
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 23297835257
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc8c33200fc80332c0f34c3cdc0cc8c00d0030700c10c33000300c3c330f0cc33003cd
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff30f0c00ff00f0c3f03cfc0f03c3c3c0f300303c0cc0030000f00030c00ccf03
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 779435277
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc30400c10c33330ccc030730f00c0333030000c030300c3c3300c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0ccb0032c0f34c3cd300cb00cd30334f3c10cf0733c10033403cd
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e03c38c30e00c3b030e0cc3b03f230fc8c0f2003cb00f200fc8c00e
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33ccccc0f3333ccf033330ccf3f0e33c383f0e00ccc3333
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 811435337
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0cf03fc0c0c
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333c8ff20cf83cd0304cc13f04332
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 811435537
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333c8ff20cf83cd33043c13f04332
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 23854635217
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3f07c0dfc340c100c0cf03fc0cc1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33ccff330fc0feff343320cf8333
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 827435237
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20cf83cd0304cc13f04332
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 827435277
noncomputable def c1154tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ccfc30f30c0cc33330cfcc33300c3c03030f0000c330300f3c3f00c
noncomputable def c1154tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ccfcf3033cc3f333fcccccf33f0cc0f33330ccffc3030cc3c3333ccc
noncomputable def c1154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c1154tlll c1154tllr
noncomputable def c1154tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd00f343fc1ff30433c130334f0c1fc307ffcccff30ffcc00304fcc1
noncomputable def c1154tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf2cf3c8ccf2fc3c80cf2f33c830f2cc3c8c0f2f00c80332f03c8f0f2
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1154tlrl c1154tlrr
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1154tll c1154tlr
noncomputable def c1154trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff2cffc8cff2fcfc80ff2f3fc833f2ccfc8c3f2ff3c803f2f0fc8f3f2
noncomputable def c1154trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3e303f80f3e3ccfbf33e33cfbc33e0ccfbc03efffc8c03e30cfb333e
noncomputable def c1154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1154trll c1154trlr
noncomputable def c1154trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fe3cffbc3fe00ff8c3fe0cffb3cfe3f3fbccfe033f8ccfe0f3fbfcfe
noncomputable def c1154trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccc0f330cccf33333cccf3ffe3fffbcffe03ff8cffe0fffbfffe
noncomputable def c1154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1154trrl c1154trrr
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1154t⟩
theorem c1154tlll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlll.values = true := by
  decide +kernel
theorem c1154tllr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tllr.values = true := by
  decide +kernel
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c1154tlll c1154tllr (by decide +kernel) c1154tlll_closed c1154tllr_closed
theorem c1154tlrl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlrl.values = true := by
  decide +kernel
theorem c1154tlrr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlrr.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1154tlrl c1154tlrr (by decide +kernel) c1154tlrl_closed c1154tlrr_closed
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trll.values = true := by
  decide +kernel
theorem c1154trlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trlr.values = true := by
  decide +kernel
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1154trll c1154trlr (by decide +kernel) c1154trll_closed c1154trlr_closed
theorem c1154trrl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trrl.values = true := by
  decide +kernel
theorem c1154trrr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trrr.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1154trrl c1154trrr (by decide +kernel) c1154trrl_closed c1154trrr_closed
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 827435477
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc80cf20ff0400c10cf0403cd0fff033fcfcff03f3c000c030f0fc3f3fffc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff80f330fffbf3fe03ff8fffe0cff8f0fefc3fbf03e03fc8fff203cf8f3fe
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 4670635217
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0304cc13f04cf000c0c303cc0ff0
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33303cc33203343cd00c833e
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3393835237
noncomputable def c1157tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc333f03cfc3f3f0cc3c3f0f0000c300300c3c033f0
noncomputable def c1157tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33300ccf0330f0ccc0033c00c3ffc3fff00003000cc
noncomputable def c1157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1157tlll c1157tllr
noncomputable def c1157tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307cfcc3ff33ffccfcf300fccc0f33c3cc3cf330fcc
noncomputable def c1157tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc103f070fc133f04c3c1f030403c1c0f07c3c1
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1157tlrl c1157tlrr
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1157tll c1157tlr
noncomputable def c1157trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff37cfcd0ff373fcdfcf340fcdc0f37c3cd3cf370fcd
noncomputable def c1157trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3203ccb0f32f3cc8f33200ccb0332f0ccbf332
noncomputable def c1157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c1157trll c1157trlr
noncomputable def c1157trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccf3ff2fffc80f33ccfcbf3f23fccbff320cfc83ff2
noncomputable def c1157trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f0fc3f3f0f3fc3f0f0f3fccfff3303c3fcf0f
noncomputable def c1157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c1157trrl c1157trrr
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1157t⟩
theorem c1157tlll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlll.values = true := by
  decide +kernel
theorem c1157tllr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tllr.values = true := by
  decide +kernel
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1157tlll c1157tllr (by decide +kernel) c1157tlll_closed c1157tllr_closed
theorem c1157tlrl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlrl.values = true := by
  decide +kernel
theorem c1157tlrr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlrr.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1157tlrl c1157tlrr (by decide +kernel) c1157tlrl_closed c1157tlrr_closed
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trll.values = true := by
  decide +kernel
theorem c1157trlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trlr.values = true := by
  decide +kernel
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c1157trll c1157trlr (by decide +kernel) c1157trll_closed c1157trlr_closed
theorem c1157trrl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trrl.values = true := by
  decide +kernel
theorem c1157trrr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trrr.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c1157trrl c1157trrr (by decide +kernel) c1157trrl_closed c1157trrr_closed
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 4673835237
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c13c33030cccc333f0cc30030f0f0fc3c030f0000c30030cc3c3c00c
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc332f0cc803323cf37f3cdc0ccbc3cd0cf3703cdf030403cd30f3733cd
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33c3cccf3f20cfcb33f2fcfcb03f230fcbf332cccc8f33200fcbc3f2
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c3f0f33c3fcf0fcfc3fff3303c3f3f33f3ccc3f333fccf0f0f
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 8513835237
noncomputable def c1159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c6dd8b04d5e000e2c13578e338b04d5f38ce2c0003800389000000000602aa500001804d54000143000046d8d24
noncomputable def c1159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8053550e365744d5538d95d000d0e36ee0026b1b75512aa500719d8aa9519c676000d4e36ee0
noncomputable def c1159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473291588) c1159tll c1159tlr
noncomputable def c1159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e0809ac671b3d00011b759a53554e3362900016ec6c7535500036294d5438cd8a409a8071b3d
noncomputable def c1159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1338db15c0007636483001238db15c004dbb1ada026a01b1ea809ac66c7aa001201c6b680000e36483
noncomputable def c1159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96125826) c1159trl c1159trr
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 465693) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x236ece361c6d38cc719dbb18ce201c40018000), (unpackWindows 4 3 5 0x26a9aa80048000), c1159t⟩
theorem c1159tll_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tll.values = true := by
  decide +kernel
theorem c1159tlr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tlr.values = true := by
  decide +kernel
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473291588) c1159tll c1159tlr (by decide +kernel) c1159tll_closed c1159tlr_closed
theorem c1159trl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159trl.values = true := by
  decide +kernel
theorem c1159trr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159trr.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96125826) c1159trl c1159trr (by decide +kernel) c1159trl_closed c1159trr_closed
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 465693) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
