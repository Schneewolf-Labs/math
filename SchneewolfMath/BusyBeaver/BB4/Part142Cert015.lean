import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c741M : Machine 4 := unpackMachine4 12227171297
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c3ffc3300c0ffc0f3f003fc33ff00cfc330f03c3c0f030000c330300c3c333f0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd00ff4c3fd0c3f40fc1303f730fdcff300fcc33f30c3cccc33003ccccf3000c1
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33ccccc0f3330ccf303300ccc3333300cc033203cc83ffd03ff4cffdcfff43033
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf03f3f0fcfc0f3cc0cf00f3cc3cf0033ccff33003c0cf3cfcccc0f330fcf00cf
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 14787171297
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3000c1cc330330c0fc3333cccffc00ff00ffc033f0000c33030ccfc3300c
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300fcc3f333fccc0ff303cc0f32300cccffd303f40ffd00cc80cf3
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18627171297
noncomputable def c743tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a98077c349b6601df0d00048064a1c0013719287134880777a8000177dc601348800050c000000006022a480001809b520000601348ddf750c
noncomputable def c743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6438200017190e0b1368003ba50000fbbee9409a0eefbc5a454000ee955368003ba5001377ddf4000000032010000fb8c805b368003ba5
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716969958452) c743tll c743tlr
noncomputable def c743trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a9ddf76bf9b6777ddafc09a3ee38938aa601ddafe6d980776bf9b660001a3e789800068f6cda000120f13680004830000321d20c09a0003893
noncomputable def c743trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cdafbbe77db368eef9dfa454fbbe77d536beef9dfc4f0000e77e9150eef9df6cda000e77d53c00039df6cf0000e77d5368eef9df
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457738758623) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823135691907) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5df700eefbbc777dc6400c8fb8c0018000), (unpackWindows 14 3 5 0x313c367854f004d2789cdb38aa69a47136b66d54db48a80048000), c743t⟩
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tll.values = true := by
  decide +kernel
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlr.values = true := by
  decide +kernel
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716969958452) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trl.values = true := by
  decide +kernel
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trr.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457738758623) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823135691907) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 21187171297
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30733cccff303f0ccc030330ccc3303ff0ccfc00ff0cc3c00030cc0c030f00cfc33ff0
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffccff3033ccc3f3300fcc03300cc80f3203ff4c0fd00ff4c3fd33ff4c0f3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 23747171297
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333ff0cc030330cccfc00ff0000c330300cfc03ff0
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd03f04c0fd03ff73fcc0cf3333cc0ff3000c1
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc3ff2cffc8c0330cfcb33f203cc830f2cc3c80ff2
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03f30fcc0ff333fccc0ff
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 25027171297
noncomputable def c746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0fcfc00ff00ffc333f0000c330300cfc0f3f0
noncomputable def c746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3303f0ccc333f00cfffc3300c3c030330c
noncomputable def c746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c746tlll c746tllr
noncomputable def c746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc33f33cfcc0ff33f3cc0cf3333cc3cf300fcc
noncomputable def c746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff40ffd33ff4c0fdfff3000c103f07c0fd
noncomputable def c746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c746tlrl c746tlrr
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c746tll c746tlr
noncomputable def c746trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3300cfc033303cc0332cfff4fffdffff40f32
noncomputable def c746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfccc3f33c3cff0f3033cc33f3
noncomputable def c746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c746trll c746trlr
noncomputable def c746trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fffffccc03ff00ff3ff333fcfcff30ffccfff3
noncomputable def c746trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c746trrl c746trrr
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c746t⟩
theorem c746tlll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlll.values = true := by
  decide +kernel
theorem c746tllr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tllr.values = true := by
  decide +kernel
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c746tlll c746tllr (by decide +kernel) c746tlll_closed c746tllr_closed
theorem c746tlrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrl.values = true := by
  decide +kernel
theorem c746tlrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrr.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c746tlrl c746tlrr (by decide +kernel) c746tlrl_closed c746tlrr_closed
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trll.values = true := by
  decide +kernel
theorem c746trlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trlr.values = true := by
  decide +kernel
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c746trll c746trlr (by decide +kernel) c746trll_closed c746trlr_closed
theorem c746trrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrl.values = true := by
  decide +kernel
theorem c746trrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrr.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c746trrl c746trrr (by decide +kernel) c746trrl_closed c746trrr_closed
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 729579297
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1e01d58a40985593abd000166588040000003201000156588060f50003aa54c1f3ab2760004b2c481c4c1e3ab2761307800050c00000000601ea4800018000120192071307b2cc9d8
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98559679302616659e4c000588748383d4000120c0000c874830260000de4c0004eacb260000cb32c9800000643820012c9d5904004d5966410000cb10e080980eacb3e
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40896117437) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5996ab2cc9d403ad993ab26cb327560eac658801900018000), (unpackWindows 5 3 5 0x1304c1f07a80048000), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40896117437) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 745579297
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf333cf8033203cf8c033ccf0400c10cf07300c000c330300cc30c0fd
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1987187297
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c30ff033c03f03cc003030c033003c000c
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdcf070c10f040fdff333cc3f33cccc330ccc0f300c1
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3cccf0330ccc0f3ffcb3f23fcbf32ccc8f320fc8033
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3fff3cfccff3003c0cf
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3267187297
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301ff30001f333f0c3330fccf030ff03030f3000c0c3033c0f0c
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83fdcff703203f433dccf403dc3043c1c0f70fd
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cccfff2c0cc0f3cfcbcf20fcb0f2fcc80f233c8ff2
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033f00fcc3cff30fcf3f3ffcf0cf
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 5827187297
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc8f32fcc83fdcff40fd03070c1c3f4332
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcf33303cf033ffc80330ccf0f3
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c30f003f00fcc3cccf
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 8387187297
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc33ff0cc3c03f30cfcc33cf0cccc33c300ccc33030000c030300f0c00f30
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330400fdcff3333cc0ff3000c1cf3333f0ccc333330ccf030330c0fc3033cc
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc3ff2cffc8cc330cfc8033200fc8c3fd033f4ccfd33ff733f2
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333ccf0f3033cc3cf3303ccff33003cc3f3033ccccf303fccc30f
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 10947187297
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c80332cc0c8cffd0c0c83c32333f400c1303f733cccc3333ccccff30c3fd
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf330cccc033330cccf330ffc833f2ccfc83f32cccc80f32cfccb3ff2
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3ccccf3033c0ccf30f3cc30f33c3cc00f30fcccff33303c00cf
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 14787187297
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3fd0ccb33203f70fdff300c1c3043fd
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 21187187297
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0300ff00ffc33ff0cc3c033f0000c330300c3c333f0
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400c103f04c0fdccf303fcc0fc3330cc0cf333fcc
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc0ff20ffcb3ff203cc833f203ff4cffd00ccb33f2
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffccff3033ccc3f303fccc03f
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23747187297
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfc800c1303f403320cc3033cc000c33030cc0303fcc
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff30ffc0fff303cc0cf30ffcb3ff2300cc0ff3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 4 3 2 0xcc3300), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 25027187297
noncomputable def c757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3fd0ccb33203f70fdff300c1c3043fd
noncomputable def c757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c757tll c757tlr
noncomputable def c757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c757trl c757trr
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tll_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tll.values = true := by
  decide +kernel
theorem c757tlr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tlr.values = true := by
  decide +kernel
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c757tll c757tlr (by decide +kernel) c757tll_closed c757tlr_closed
theorem c757trl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trl.values = true := by
  decide +kernel
theorem c757trr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trr.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c757trl c757trr (by decide +kernel) c757trl_closed c757trr_closed
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1987195297
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f033c033000c0c303cc0ff0
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f43c103070c1cf043cc3f30cccfc300ccf333fcc
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f30ccf333c3cff3200cf332cff43323ccb033
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3fff3cfccff3003f30f
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 4547195297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c800c1303f7c0fd0cc30f0cc000c33030cc033f0cc
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fccfccf3f3fcfcc0cf3300ccc0f3f03cc33f3
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 8387195297
noncomputable def c760tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330cf0c0fc300ccc0f030000c03030cc0c03c30
noncomputable def c760tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccf3c333f0cffc0ff3003cc03f30cfcc330f0
noncomputable def c760tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c760tlll c760tllr
noncomputable def c760tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccccc330f0cc0f3333f0c0cc33330c0fc3030cc
noncomputable def c760tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0330400fd303f4ffccccf30f3cccff3000c1
noncomputable def c760tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c760tlrl c760tlrr
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c760tll c760tlr
noncomputable def c760trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3333ff40332300cf3cfd033f4ccfd0f3f4c3fd
noncomputable def c760trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff330fcc33f3ccfccccf333cccc0f3033cc03f3
noncomputable def c760trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c760trll c760trlr
noncomputable def c760trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f30c3fc30f33c3ccc0fcffccc00ff003fcc0f
noncomputable def c760trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fc3cf33f3c03cff033ccccff333cc3cf
noncomputable def c760trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c760trrl c760trrr
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c760t⟩
theorem c760tlll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlll.values = true := by
  decide +kernel
theorem c760tllr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tllr.values = true := by
  decide +kernel
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c760tlll c760tllr (by decide +kernel) c760tlll_closed c760tllr_closed
theorem c760tlrl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlrl.values = true := by
  decide +kernel
theorem c760tlrr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlrr.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c760tlrl c760tlrr (by decide +kernel) c760tlrl_closed c760tlrr_closed
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trll.values = true := by
  decide +kernel
theorem c760trlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trlr.values = true := by
  decide +kernel
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c760trll c760trlr (by decide +kernel) c760trll_closed c760trlr_closed
theorem c760trrl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trrl.values = true := by
  decide +kernel
theorem c760trrr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trrr.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c760trrl c760trrr (by decide +kernel) c760trrl_closed c760trrr_closed
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 21187195297
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0cc0303ff03cfc00ff0cffc0f0f00cfc030f0000c33030cc3c333f0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff400c1cff30ffcc03f0733cc3cf30f0cc0fc3330cc0cf303fcc
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f30cfccc0f303cc8c033033cc3ffdcfff40ffd0cff733fd33ff40332
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3fffc3fff03fcc3ff03ffcc03ff00fc3ff303fcccff3cffccc0ff
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8387155357
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c0307cf000c3c30fcc0c0c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0ffc3cf333ff433230cc0f3
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 21187155357
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40c1f330fccff3003d
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccfffd33f7cfd3ff4332
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff333cfcf33fcfc3f
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 751859377
noncomputable def c764tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00c0c033300c3c030f0f0000c0f030fc0c3f0f0
noncomputable def c764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0030700c1c00340001ccc30f30cfcc330001
noncomputable def c764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c764tlll c764tllr
noncomputable def c764tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cdfc33433cdccf3730cd30337c0cd0c334f0cd
noncomputable def c764tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ec0cc8c332f0ccbc032000cb0032300c80332
noncomputable def c764tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c764tlrl c764tlrr
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c764tll c764tlr
noncomputable def c764trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3efc0f80c3ec30fb303e300fbc03e0c0f8f03e
noncomputable def c764trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0ccf033fc0cffc3e0f0fb3c3e3f0f83033
noncomputable def c764trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c764trll c764trlr
noncomputable def c764trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3f03cc30f3cc3cf00f33cccff333003ccc0f3
noncomputable def c764trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c764trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c764trrl c764trrr
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c764t⟩
theorem c764tlll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlll.values = true := by
  decide +kernel
theorem c764tllr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tllr.values = true := by
  decide +kernel
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c764tlll c764tllr (by decide +kernel) c764tlll_closed c764tllr_closed
theorem c764tlrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrl.values = true := by
  decide +kernel
theorem c764tlrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlrr.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c764tlrl c764tlrr (by decide +kernel) c764tlrl_closed c764tlrr_closed
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trll.values = true := by
  decide +kernel
theorem c764trlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trlr.values = true := by
  decide +kernel
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c764trll c764trlr (by decide +kernel) c764trll_closed c764trlr_closed
theorem c764trrl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrl.values = true := by
  decide +kernel
theorem c764trrr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trrr.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c764trrl c764trrr (by decide +kernel) c764trrl_closed c764trrr_closed
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 751891377
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc3323334fcd00c803e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 751899377
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0007cf000c3c30fcc3ff0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc3323334fcd00c803e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 751907377
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f333fcc3334f0c3033c0cf3c0030f0c3f30ffc3f0c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303ccf33fccccf330ccf3efcfbc3e00f8c3e0cfbc33
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 751971377
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccc33233f4ffd00f83cc3030f0cf3c0030f0c3f30ffc00c1
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 751979377
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc33233f43fd3ff403e
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 17350243397
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133073f03030f0c03c30f000c3030ccc03f0
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0e03cc03f3cc8c0e3f04c320cc830e
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 17353443397
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 17385443397
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30f83323cc8f3ef307f010304f0c00c0c0cf004c32
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18627091397
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc333ccc0f33f3433203040cd3334033
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18627099397
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0007cf000c3c30fcc3ff0
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc3323334fcd00c8c33
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18627171397
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c0f30ff0ffc0c0c33c3cf000c3c30fcc03f0
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3333ccc0f33ff43320f04cfd0ff4c33
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18627179397
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc33233f43fd3ff4c33
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 707059437
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33cfccf0333c3c0f3f03ccccf3f0f00c0f3f030000c0f0303c3c3303c
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd0cf3730cdf033430cd3c334c00df003700c1c000400c1c0034c0cd
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cfc332c0cc8c332003ccc032f00c800323cf37f3cdc00c80332
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccf0f30c3cf30f3fc3ccccf3
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 710267437
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf3400cd0030700c1c0334f33c0ccf3333cfc3c000300c0c0f0f0c00f3f33c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f0338000e30338c33200ccb0332f0cc80cf3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 713467437
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf3f33cfc0f0333ccccf3f0f00c0f3f030000c0f0303c3c0f03c
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f0cd0cf3733cd0c33730cd0030700c1c0034f0cd
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f3f0038c0cef0338c332f0cc80332300cbc032c0cc8c00e
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3cc3ccf0f3fc3ccccf3
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 726267437
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c0c3c3cf0f3000c0c30f0c3f30
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c3b30ec33800e3334fcd0ccb00e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 729467437
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013cf00013007cf000c3c30fcc0c3c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c03b30ec3383323334fcd00c800e
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 758267437
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0304ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe03cc0fec3f83fe0ccb03e33343cd3f3733e
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 761467437
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ccfb0fecffb03e3334fcd0cc833e
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1987075437
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf303c3fc3cf00fc3ff003c0f30fcc3c3000c0c300cc0cf0
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304ffcf3f03fcfff3f3c03f333cf0f033c3cf0cfc
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc83323f37fcdcccbccd0f370cdcf040cd33373cd
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3fcf3c3cccf3003f30f
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 8387075437
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c0c3c3cf0f3000c0c30f0c3f30
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3c0f33334fcd0cc800f
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 10947075437
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f3c0307cf000c3c30fcc0c3c
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033c0f330c83323ccb00f
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 21187075437
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0304ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0cc80f333343cd3f3703f
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 707091437
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfcd0cc8ccd0cf0f3c03043cd
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 707099437
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c833233340c10c34fcd3cf3ff030f3f3000c3c30f3c0001
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 710307437
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320c38ccd03043c13f34c3c0fc3ff003c0030f0c3f30f3c0f3c
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 713507437
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f33f343c133343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 716707437
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff303ccf0efc383f3cfcb0f20fc83323f37fcd03c830e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 719907437
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf3303c3c0f0333c3c3c3f0f0000c0f030fc0c0303c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc833cdccf34f3cd0c33730cdcc3f000c1c0304f0cd
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc380f0ec3c38cf0e30c38330e30cc8030ec0c3b330e
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf3cf300fcf03f3c33ccccf3c03ccc0f3033cc3cf3
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 726307437
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 729507437
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3f340c133340323cf3ff030f3f3000c3c30f3c0001
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 732707437
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8ccd3f343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 735907437
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00ccfcd03040cd3334332
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 742307437
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320cf83cd0304ccd3f34c3c3fc3ff033c0030f0c3f30f3c0f3c
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 745507437
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e3334cc13f04fcd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 751907437
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c13cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cc33e3cfbfcdf334fcd0ccbf3e
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 758307437
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e33340c10f04fcd30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 761507437
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 764707437
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340c13334ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fff80f30ff8cfef3f8ffefcf833e3cf80f2ff343320fc80fe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 767907437
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 1987115437
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c33203ccccd03043c13f34c3c0fc3ff003c0030f0c3f30f3c0f3c
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8387115437
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30c3cfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 9667115437
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0cc80f33f340c133340323cf3ff030f3f3000c3c30f3c0001
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 10947115437
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc30f00c8ccd3f343323cf3ff030f3f3000c3c30f3c00c1
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 21187115437
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0cc80f333340c10f04fcd30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 22467115437
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcfcd0304ccd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 710339437
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f0c3c333000c3030f0c3f30
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307f010304f3ccfc3ff030f3c01
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c811tll c811tlr
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0cc8c0e0c38ffd33f7cfdf0f43c13f07fc1fcf7ffd
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 726339437
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x307cc1f007c3c3cf3f0100f3f30f3c3c3000c0c303cc0c3c
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f0383323038f0e3ff4cfdf3f7f3df0f4f3d03f7ffd
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
