import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c646M : Machine 4 := unpackMachine4 1029580667
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1032780667
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32f03803dc3c4cf1f3c703d
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1048780667
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff0f0fc0f3f0fcfc0c0f03c3c0000030000f00030fc
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf43c3d3f0f4333d000f4303d003c403f103fc4f03d
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0eff038f3323c03bf00e00ff4f0320c3f40cfd0f3f4fc32
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cffc33fcccff0f33f33bfccefcc38f0cefc33bf033
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1061580667
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1064780667
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403d00c7c3103c4cfcf3f3c000000c0030f0ffc
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 1080780667
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403103c43f133f3cfc0000c0030f0ffc
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1093580667
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcce3f3bfce303bc0efff4c32f0c8cce
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1096780667
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1c0c40f133c7ffcf3f0ffcf0f00003000c3c33f0031
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f33bfcef0c8ffdfff7c0e0ff4cfdf3f703dffc403dc3f73fd
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1099980667
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4ffcfff0031f0f0cfc0000c0030f3cfc
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38032c0cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf3bfce30cfccef0380cec3383ce
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1112780667
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31003c43cfc0cff03ffc0c0f03c3c0000030000f00030fc
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfd0cff400fd3c3f40cfd0f0f4333d03fc4003d0c0f43f3d
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30e3fc38ff323c038fc0e3c0c8fc3203ff43ffd3fff4f332
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f338f3ce3ff3bf333
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1115980667
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f10cff03ffc000c43c3c0c3f03c000000030000c0f03cfc
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c8fc320fff4fffd000c833fd3cff4f0fd000f400fd3f3f40ffd
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc38f0ce0cc38f30e0fc380c0e0f038300e3fcc8000e3c038fc0e
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cc3c33ff0cc30333cf38ffcefc0cff333
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1125580667
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0cbc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1128780667
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1131980667
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1141580667
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc00c40f133f3cfc0000c0030f0ffc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1144780667
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1176780667
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c3f03cfc000c4303c0000030000f0003c3c
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c800fd033f4333d000f4303d0f0f43f3d
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ce3fc38f0ce3f338fc0e3ccc8ff323c038f30e
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff33fc0cffc33fcccff0f3
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1192780667
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0f8cfef3f8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1205580667
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3203c403d33f8ffcfff0c3c0000c000ff0031
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1208780667
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfefffbc320ff4ffdfff7c3e
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 8898380667
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c0000c0030f033c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf200f7c3233cbc33
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 79500667
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc32f03803dc3c4cf1f3c703d
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 143500667
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc32f03803dc3c4cf1f3c703d
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 399500667
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc003003f4003d0c0f4f032003c430fc000c4f0000000030000c0f003f1
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 527500667
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003f0c803d30c8c0e00c4cfcf3f0c3c0000c0003f00f1
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 719500667
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc32f03803dc3c4cf1f3c703d
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 783500667
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc7f0fc000c730310c0f030fc0000030003c00330fc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccf0323c03bf00ecc0f400fdfcfc4003d0c0f7c0fd
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1039500667
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4003d0f3f00031003c4ffc00c0f0f0c00000030003cf0030fc
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf33c038f30e0fcf40cfd3c0c8ff0e
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 175500667
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0f803dc3c4cf1f3c703d
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 2575660667
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc70ff1c03c70031003c7c0f1fcff033fcccff0303c000003000cc0f00031
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cef003cf032c0ff7c3fd3c33830fdcc3f4003d3ffc7fff1c00f403fd
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 3855660667
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13ffc40031003c7c0f1cc0f033fc0000030000c0f3f3fc
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003cf0323c33bf0ce00ff7c3fd000f430fdcc3f70032
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 8975660667
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0323c33830fd000f4f03d00ff400f1000c4f0310c0f000000c003f0000cff00ff1
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 10255660667
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cef003c03fd000f430fd3c0c80031003c4303c0000030000cff00ff1
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 21775660667
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3daf2810000043ca040002daf281cef200037733bcb5eddd42c7200037700000002281cef203b7750002b5ed8bc2c7203b775000280088bc000000004000028000408000a05b62f0b1cb5eddd4
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8e76005f32779d8017cc9de76f6d7324058bdb5cc98e76f6d73240588017cc98e7676d7324002bdaf6c5016276d7324002800b6c5000005b5e5400035ed795000a76bdb1779d9db5cc9
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34709) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xde760000e0805880005a2cef2f6bdbb73bc9daf6ed2c72f6bdbb639d8000382cef2001dbb779db5ed7e52c72001dbb4058b5ed7e58e7603b5f9779d80ed7e58e76d7b5f94b1c9daf6ed
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c64d7b6aff3b935edabf2c6403b6aff3b90000b9f2c640002ebf3b900edabf8e76f6be4db79d9daf9360162f6be4d80589daf936de76001e4d8058800b9368e7676be4db79dbdaf936
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447460301110) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757510629) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3daf3b5ed7b40b680ed001600200038000), (unpackWindows 7 3 5 0x1bcee39de7792c7202c40028000), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34709) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447460301110) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757510629) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 23055660667
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff433fd03fc4003d0c3f43ffc000c4303c0000030000cff000f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fffcfff3ff3bc03ff03fcfff23c338f0f20fff4f0323cfc8f3ce
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 2607660667
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400000cd2817cf604adf11f3db72b7c47cec0000a0400280067b4000a04aded000280003080000000040276280001007cf60009ed0002b72b7b4
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7cf6b6e56f4057a56dccd000a00256f5f3d80095bd000ab6e56f4000372b6957ce804ae2d40000006695000195b4a05f3b0002695000004ada55f3a372b8b5
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39244417) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2be6dcadbb76f9b72b6eddbe60137764af9812b6eddbe604adbb4af9e571dd1dbe795c7744af9a571dd1015f95b73367b7e56dccddbe695c7744af9804ddd9
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf9e56da67dbe795b699f6f98000b272be695b699f6f9a56da67015eb6e66ba7b7adb99ae015e000126805780099ae9ede00266b8af98000b27
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729317500042) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729356745933) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2db9cada95b5b95812b001200180010000), (unpackWindows 8 3 5 0x7cf6f9db6f995f39ede02bc0028000), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39244417) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729317500042) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729356745933) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 7727660667
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff4f0fd00ff4003d003c40ff10c3f43ffc3fcf033fc3c0f000000c000303c3ccf00031
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcffc33ff3cf3fff8f0fe3cffbf00ffcfcbf032fc3c8fffd03ff43ffd3c0cbfff2
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 9007660667
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf00f00ff4f03d0c3f4f03203fc40031003c4303c0000030000cff0003d
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14127660667
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x334a04000256d2817c6604adf91f19e6eb7e400000008a04002812b7b4000b9baded0002800030800000000401f1a8000100000a0019ed1f1980027e4
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8cde0166f14057a579bc5000abcdd6f5f19af375bd015e0166f15f1980095bd000a2cdd6f400066eb69500000019a54000012b695000a00256f5f198b375bd
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97964673) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15e00262ba33780098ae9be2000b356337800048a015e0001268af8e6ebccd9be39baf334af8812bccd015f75e6f16337dd79bc59be204af334af88002cd5
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf8dd799df9be375e677e6f880599df2be295e677e6f8a5799df2be20002a9e6f88000aa78cde2cde2b8057af378ae8cdebcde2b8af880599df
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23499864238) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420119149509) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x175e52bc80595e6e2cdf375812b001200180010000), (unpackWindows 7 3 5 0xf8ce6f895f18cde02bc0028000), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97964673) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23499864238) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420119149509) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 15407660667
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03d03fc4003dfc0f7f0310fff000310c0f000000c003f0000cff000f1
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff3fff8f0fe3cffbf03fffff43ffd3fff7f3fd0cff4f3fd03ff4f032
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 16687660667
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8795000005b5e54000010f2810000b6bca0400065af281000a05b62f0002ef2d8bc000000004000028000408000a00222f00000002281
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c667de7754058ef3bccd8cebbcef336b3aef3bccd016203ef33633a80fbccd000a002db140029f796c5000b9de5b16b3a80fbccd
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116578197) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58e7799b68cea001e7b805880005a20162002e6d80589f799b69d66001f77633b80003822c679de7756759e779dd52c66001f776b3b8000382
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d67bceeb9cb1980fbae79d6603eeb9cb19ef3bae7aceb9de67ba7598000b9f8cea7de67bab3a9f799ee8ceb9de67b8b198000baf
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970641005038) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704117571029) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379d80fbcef27de7796816d001600200038000), (unpackWindows 7 3 5 0x159d633aceb32c6602c40028000), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116578197) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970641005038) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704117571029) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 21807660667
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd03fc4003d0c3f43ffc000c4303c0000030000cff000f1
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3fffbf03ffc3fcf0323c3f83ffd3cff40ffd3fff4f3fe
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 23087660667
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0fc03fd000f430fd3c0c80031003c4303c0000030000cff00ff1
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1295820667
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef33b03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 2575820667
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef33b03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 3855820667
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bc9ce080006779382b52c0000e080001ce73820001939ce08000010f28100000021e5400280089bc00000000400002800040800000008a04acb0000382
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1580002cbc00800fbb6700207de776810b0007a6e85a80002c7c10b00fbcd20158001f7680006f3bcc20166000168800280fbcb2000a002d93a16a0007dda
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33003542) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379d80fbcef27de40046f27c9ce739c0038000), (unpackWindows 6 3 5 0x10b42d4002002b00028000), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33003542) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 7695820667
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f7c3233380310000c0030f00f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 14095820667
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 20495820667
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c40f13300fc00000c003c00c3c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffffc8ccef0cbf32f3c8fce
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1311820667
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc030f0f3c0300cc00000c003c003c0
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fff23338fcef0cbf3203c403d0cf7cf2
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 2591820667
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00f7c3233380310000c0030f00f1
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 3871820667
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc3203c83f200c40f10000c0030f003d
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 7711820667
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fcef3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 8991820667
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fcef3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 10271820667
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c3c0000c003c00f3c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f383f2fcc80f2f3cbff2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 14111820667
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c00c4cc00000c003c00fc0
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f3bcf20cf7c32fccbff2
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 15391820667
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f333803df0cbcce33c403103c4c3c0000c00f0f3cf1
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 20511820667
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00310300cc00000c003c00fc0
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffc8cce3f3bf3200f433df0cbcf2
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 21791820667
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fcef3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 23071820667
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c3c0000c003c00f3c
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f383f2fcc80f2f3cbff2
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 2607820667
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fb03df3c403df0cb0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 14127820667
noncomputable def c707tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5cef2b8bc00005000068bc0000536f2b8bc000055ef2b8bc00005000003082c675000003080000000000100015b7000001009d5b700000100ac67500000308
noncomputable def c707tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2c67500b798ecac6755ef2b8ec2c675cef2b8ecac675cef2b8ecac67536f2b8ec2c675000068ecac675000068ec2c67536f2b8ec2c6755ef2b8ec
noncomputable def c707tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21486868668) c707tlll c707tllr
noncomputable def c707tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x50005bcb5000005ef2b79500000cef2b7950000000b797950000016f2f2810000000006795000000000228100000000cf28100000de56f2810000036f2b795
noncomputable def c707tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2c675de7795c52c675caf795c5ac675caf795c500005de7795c5ac67501b795c5ac6750005bcb50000501b795c52c67501b795c500005caf795c5
noncomputable def c707tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781155767270581) c707tlrl c707tlrr
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3032955592612076) c707tll c707tlr
noncomputable def c707trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9d63336f2bdd50163300006dd59d63300006dd50163336f2bdd58ceb1de57bccd000b116f3bccd000b1000dbccd8ceb1000dbccd000b1de57bccd8ceb116f3bccd
noncomputable def c707trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8ceb10000049a000ad00002ddd8cead00002ddd000b10000049a0163300b79dd59d6335ef2bdd501633cef2bdd59d633cef2bdd59d63300b79dd5
noncomputable def c707trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24409892109781) c707trll c707trlr
noncomputable def c707trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8ceb10005b9e62c675000096c6ac675000096c6000b10005b9e6000b1de7799ae8ceb1de7799ae8ceb101b799ae000b1caf799ae8ceb1caf799ae00005000096c6
noncomputable def c707trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d63300002aef0163316f3bae79d63316f3bae70163300002aef01633de57bae78cead00000ba701633000dbae79d633000dbae79d633de57bae7
noncomputable def c707trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 743029345191) c707trrl c707trrr
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 760238021038) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3032959312958917) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x16f3bde57b000db0005bde779caf7901b7900b79cef2b5ef2b36f2b000060000200000), (unpackWindows 10 4 5 0xac6752c6759d633016338ceb1000b18cead000ad0000500000), c707t⟩
theorem c707tlll_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tlll.values = true := by
  decide +kernel
theorem c707tllr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tllr.values = true := by
  decide +kernel
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21486868668) c707tlll c707tllr (by decide +kernel) c707tlll_closed c707tllr_closed
theorem c707tlrl_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tlrl.values = true := by
  decide +kernel
theorem c707tlrr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tlrr.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781155767270581) c707tlrl c707tlrr (by decide +kernel) c707tlrl_closed c707tlrr_closed
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3032955592612076) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trll_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trll.values = true := by
  decide +kernel
theorem c707trlr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trlr.values = true := by
  decide +kernel
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24409892109781) c707trll c707trlr (by decide +kernel) c707trll_closed c707trlr_closed
theorem c707trrl_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trrl.values = true := by
  decide +kernel
theorem c707trrr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trrr.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 743029345191) c707trrl c707trrr (by decide +kernel) c707trrl_closed c707trrr_closed
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 3) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 760238021038) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 3) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3032959312958917) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 15407820667
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c43ffc000c4303c000003000fc00033fc
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4f0fdfc3f7f03d03fc4003d3c0f430fd
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c708tll c708tlr
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffcf03f3cff8fffefc0fc30feffff4f0320fff4f3fdfcff40ffd3fff4f0fe
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 21807820667
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff430fd03fc4003d3c3f43ffc000c4303c0000030000cff000f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3fff8f03ffc3fc30fe3c3f8fffd03ff43ffd3c0c8f3fe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 2623820667
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc4cfcf3f0c3c0000c00f0f0031
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fc3e33fb0fdc0f40fdf0cbcfe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 7743820667
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ffbcf2f0cbf32ffc80f13cf00313c00000300030030f003d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 9023820667
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cc00000c003c00fc0
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffc8cfe3ffbf3200f433df0cbcf2
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 10303820667
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f100f4c3c0000c003c00f3c
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff83f2fcc80f2f3cbff2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 14143820667
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f003103c7c3c0000c0030f0cfc
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 15423820667
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffcfefff8cfff0cbc3e0ff4ffdfff4cfe
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 16703820667
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00f7c3233f80310000c0030f00f1
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 20543820667
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffc8cfe3ffbf3200f433df0cbcf2
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 21823820667
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 23103820667
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc320fc8cfe00c40f10000c0030f003d
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 5187180667
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc32f3c403dc0f4003
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 5251180667
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc32f3c403dc0f4003
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 5571180667
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc32f3c403dc0f4003
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 5827180667
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc32f3c403dc0f4033
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 7683180667
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf0f3c00c4f000000c000c00c3c
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffc8ccf0f3fcf2f0cbf3233c8ff2
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 8963180667
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffc8ccffcc833df0cbcf203c4f3c00c4f000000c0030f003d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 10246380667
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc030f0f3c0300cc00000c003c003c0
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff20c38ccff0cbf3203c403d0cf7cf2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 10249580667
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00f7c320c380310000c0030f00f1
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 10262380667
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c38ccff3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 10265580667
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c38ccff3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 10278380667
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c00c4cc00000c003c00fc0
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c33e333fcf20cf7c32fccbff2
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 10281580667
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffcf8ccf0cf803df0c8f3e33c403103c4c3c0000c00f0f3cf1
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 10294380667
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00310300cc00000c003c00fc0
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffc833e333ff3200f433df0cbcf2
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 10297580667
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cf8ccff3cbc32fccbff203c4f3c00c4f000000c0030f003d
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 11587180667
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c00c4f000000c000c00c3c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fff2f0cbf32f3c8003
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 11651180667
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c43313300fc00000c003c00c3c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf000c30f333fcf20cf7c32fccbff2
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 11907180667
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf2000c03d00c40f130f00003000f003cf3c32
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 11971180667
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf2000c03d00c40f130f00003000f003cf3c32
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 12035180667
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c3c0000c003c00f3c
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c30f333fff20ccbf32f3c8003
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 12227180667
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf200cc03d00c40f130f00003000f003cf3c32
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 12547180667
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00310300cc00000c003c00fc0
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0330c3cccffccbcf200f433df0cbff2
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 12611180667
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf200cc03d00c40f130f00003000f003cf3c32
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 12675180667
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f100f4c3c0000c003c00f3c
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcc30f333fff203cbcf20fc8033
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
