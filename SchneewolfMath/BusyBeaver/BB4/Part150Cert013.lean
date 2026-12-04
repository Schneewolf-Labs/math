import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c1065M : Machine 4 := unpackMachine4 3864788657
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x157d5e540548003795000037b1e54000000328101f2fabeb200548000281000157c8a0407c82afac801f2fabeaa000282afac885f20002aa000000001802a4a0000600002800048c01f20abeaa0002beafac8
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf57d60fcf0b800383f000e37b20fc0783eaf55601e001beec807802af55601e00abe5780003eaf91e0000fabce0a178000050e000f57d5f94003d5eacc1000f57cb304f0b80157e50000f63ce08002806f626
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033879203009) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea0055f5782af00de37b00018000), (unpackWindows 6 3 5 0xf0b80f00152001c0028000), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033879203009) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 16664788657
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xeacab3140004b357953c6e002b3140000dec79500012cc8a0405480037950000acd5e540000003281000b9966b200548000281000a0566b2000000001802a4a0000600002800048c000b9566b200002b32281
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf2cd62fc0038dec8bf000eacd62fc078815995e01e39565558078e6595563c6e000e2fc078806fbb200019966478002806f6268de20001438003ab32cc50000f63ce0800066af382000195664780788159556
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018342597) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6659cab2056659aab35566401bc6f64b2a565400280018000), (unpackWindows 6 3 5 0xf1b80f10152001c0028000), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018342597) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 89588657
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc7f3103c7ffc03f3cfc0ff3c31
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff4f3d30f7c3d0cf7f3d
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30f38fceff38cce03c83f2033bcce
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 153588657
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31fcf3cfcfff0331
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fd0cf4f3dfcf4cfd
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 217588657
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 409588657
noncomputable def c1070tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1070tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c1070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1070tll c1070tlr
noncomputable def c1070trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1070trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c1070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1070trl c1070trr
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tll_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tll.values = true := by
  decide +kernel
theorem c1070tlr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tlr.values = true := by
  decide +kernel
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1070tll c1070tlr (by decide +kernel) c1070tll_closed c1070tlr_closed
theorem c1070trl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070trl.values = true := by
  decide +kernel
theorem c1070trr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070trr.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1070trl c1070trr (by decide +kernel) c1070trl_closed c1070trr_closed
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 473588657
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 537588657
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31fcf3cfcfff0331
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320ff4ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fcce0fc80ce33383ce
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 601588657
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31fcf3cfcfff0331
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20ff4ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff380030c0c3ce0338ccef338fce
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 729588657
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff4f3dffc7c3d0cf7f3d
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f38fceff38cce03c83f2033bcce
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 793588657
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 857588657
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1049588657
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0cf4f3d0fc7ff1f0f7f3d
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f38fceff38cce03c83f2033bcce
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1113588657
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff4f3dffc7c3d0cf7f3d
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f38fceff38cce03c83f2033bcce
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1177588657
noncomputable def c1079tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1079tll c1079tlr
noncomputable def c1079trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1079trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c1079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1079trl c1079trr
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tll.values = true := by
  decide +kernel
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tlr.values = true := by
  decide +kernel
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079trl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079trl.values = true := by
  decide +kernel
theorem c1079trr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079trr.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1079trl c1079trr (by decide +kernel) c1079trl_closed c1079trr_closed
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1241588657
noncomputable def c1080tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31fcf3cfcfff0331
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1080tll c1080tlr
noncomputable def c1080trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tll.values = true := by
  decide +kernel
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080trl.values = true := by
  decide +kernel
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 90388657
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf3f3cf0f003c30f033c0fc00f0f3c033000c3c30fcc3ff0
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13cc7f3133c7ffc30c43fc33f3cfc3ff3c31
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe30380023ff7ffd0c0bf3d33f7c3dffc4c3d3cf7cfd
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0033f3bfce0c0cccef33bf0e0c38f0e03383ce
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 154388657
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c33ce00c0c0f0e03008030e0c338f03d003c403f10c3f00030fc0c0303c3c0c4f0fd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 3 3 2 0xf0c0), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 410388657
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023ff7ffd000800e
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030cfce333bcce0f3bfce
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 538388657
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023ff7ffd000800e
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030cfce333bcce0f3bfce
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 602388657
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023ff7ffd000800e
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030cfce333bcce0f3bfce
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 794388657
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf4ff1ffc4c3d03c4cf1f0c4f31fcc7cf1
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e3c3800e303bc0efff400233f7cfd3ff4302
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f38fce0338ccef33bfce
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1050388657
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0efff400233f7cfd3ff4302
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f38fcefc38ccef33bfce
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1114388657
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf43f1ffc7c3dfcc40f13ff3ffcf0c7cf1
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0008302f3f4ffdfff400e
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccfce333bcce0f3bfce
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 1242388657
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023ff7ffd000800e
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccfce333bcce0f3bfce
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 91188657
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0c0800e303bffd33f7cfd3ff4002
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff3bcce3c3bf0e33383ce
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 155188657
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc4331fcc40f1fff003133f3cfc3ff3c31
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0800efff40020c0bcfd0ff40fdf0f7f3d33f4ffd
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c3ce3f3bfcefc38ccef03830e3c3bcce
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 219188657
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038002f3f4ffdfff4302
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff3bcce3c3bf0e33383ce
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 411188657
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038002f3f4ffdfff4302
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff3bcce3c3bf0e33383ce
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 475188657
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31f3f3ffc00c40f1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383c20038c0efff400233f7cfd3ff4302
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3bfce000fcce3c3bf0e33383ce
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 539188657
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038002f3f4ffdfff4302
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff3bcce3c3bf0e33383ce
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 603188657
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038002f3f4ffdfff4302
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff3bcce3c3bf0e33383ce
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 731188657
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31fcf3cfcfff00f1
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383020f0800e3ff7ffd33f7cfd0ff4002
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff38033333bcce0c38f0efc383ce
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 795188657
noncomputable def c1098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1098tll c1098tlr
noncomputable def c1098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0c0800e303bffd33f7cfd3ff4002
noncomputable def c1098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfceff3bcce3c3bf0e33383ce
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tll.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tlr.values = true := by
  decide +kernel
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098trl.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098trr.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 1051188657
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00083020038ffdfcf4cfdf3f7ffd
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f38fceff38cce0c38f0efc3bcce
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 1115188657
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038002f3f4ffdfff4302
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfceff3bcce3c3bf0e33383ce
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 1179188657
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383023ff7ffd00080c2
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffce00cc3cefc38ccef338fce
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 1243188657
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023ff7ffd000800e
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccfce333bcce0f3bfce
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 91988657
noncomputable def c1103tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f0f3c333000c3030f0c3f30
noncomputable def c1103tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3cc3f333cc0f0c3cf0f0f3c
noncomputable def c1103tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1103tlll c1103tllr
noncomputable def c1103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4f3dfcf4c3d3fc7ff1f0f4cf103c70f13cc7ffc30c7c31fcc7cf1
noncomputable def c1103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1103tll c1103tlr
noncomputable def c1103trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323ff7ffd00c8c32
noncomputable def c1103trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3830ecc38c0efcc800ec03bc0e
noncomputable def c1103trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1103trll c1103trlr
noncomputable def c1103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0ff03f00cf03330ffcecf38fcef3380cec338cce0f38c03
noncomputable def c1103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1103trl c1103trr
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tlll_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tlll.values = true := by
  decide +kernel
theorem c1103tllr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tllr.values = true := by
  decide +kernel
theorem c1103tll_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1103tlll c1103tllr (by decide +kernel) c1103tlll_closed c1103tllr_closed
theorem c1103tlr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tlr.values = true := by
  decide +kernel
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1103tll c1103tlr (by decide +kernel) c1103tll_closed c1103tlr_closed
theorem c1103trll_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103trll.values = true := by
  decide +kernel
theorem c1103trlr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103trlr.values = true := by
  decide +kernel
theorem c1103trl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1103trll c1103trlr (by decide +kernel) c1103trll_closed c1103trlr_closed
theorem c1103trr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103trr.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1103trl c1103trr (by decide +kernel) c1103trl_closed c1103trr_closed
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 155988657
noncomputable def c1104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3281b566000163736a80039bc01520000a06d598000281000a000123336a80009ac00000000600a928000180acca0000600f6a80039bc
noncomputable def c1104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf6a800b64ecdaa002d9380003d90382000037b2058002806f62601ec01beac4f9b006fab1b566000de54f9b000bab1ce6c002eac739b006fab1
noncomputable def c1104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682810261) c1104tll c1104tlr
noncomputable def c1104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9cad90cdace72b64336b39b0dec856000eb64336807cad90cdace6c05b215807b0dec856cdaa01bd93807b016c8563e6c05b2158f9b0dec856
noncomputable def c1104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7237b2d0c0038decb4301f237b2d0cf9c8decb4301f205b2d0cf9c816cb4301f2f643368f9cbd90cdace72f64336b39c816cb43
noncomputable def c1104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1004080346) c1104trl c1104trr
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059380983374) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x378dec02d8002c0018000), (unpackWindows 13 3 5 0x67393e7203e739b1f3601ed9b54f6adab30152001c0028000), c1104t⟩
theorem c1104tll_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tll.values = true := by
  decide +kernel
theorem c1104tlr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tlr.values = true := by
  decide +kernel
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682810261) c1104tll c1104tlr (by decide +kernel) c1104tll_closed c1104tlr_closed
theorem c1104trl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trl.values = true := by
  decide +kernel
theorem c1104trr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104trr.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1004080346) c1104trl c1104trr (by decide +kernel) c1104trl_closed c1104trr_closed
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059380983374) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 411988657
noncomputable def c1105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff13cc7f31fff0c31f0c40f1
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1105tll c1105tlr
noncomputable def c1105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c383320038c0e3ff7ffdfcf4cfdf3f4032
noncomputable def c1105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30f38fcefc38ccef33bfce
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tll.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tlr.values = true := by
  decide +kernel
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105trl.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105trr.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 539988657
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330cfce333bcce0f3bfce
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 731988657
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333ccfce333bcce0f3bfce
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 795988657
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333ccfce333bcce0f3bfce
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 1051988657
noncomputable def c1109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d03c7cf1fff3c31fcc7ff1
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1109tll c1109tlr
noncomputable def c1109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e00c8332f3f4ffdfff400e
noncomputable def c1109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30f38fce0338ccef33bfce
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tll.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tlr.values = true := by
  decide +kernel
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trl.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109trr.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 1179988657
noncomputable def c1110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f7f3d33f7cf1f0c7f3103c7ff1
noncomputable def c1110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1110tll c1110tlr
noncomputable def c1110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800efff40320cc8c0e
noncomputable def c1110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333ccfce333bcce0f3bfce
noncomputable def c1110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1110trl c1110trr
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tll_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tll.values = true := by
  decide +kernel
theorem c1110tlr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tlr.values = true := by
  decide +kernel
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1110tll c1110tlr (by decide +kernel) c1110tll_closed c1110tlr_closed
theorem c1110trl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110trl.values = true := by
  decide +kernel
theorem c1110trr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110trr.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1110trl c1110trr (by decide +kernel) c1110trl_closed c1110trr_closed
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 92788657
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1f0c4f31f3f3ffc30c7f31
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380320cc800ef3f4ffdf0f7f3d33f7ffd
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f38fceff38cce0c38f0efc3bcce
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 156788657
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3d0cf7f3df3c7ff1f0c7f3103c403d
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f20fc800efff4032f3f43fd3ff4332
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c3333bcce0c38f0efc383ce
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 220788657
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1113tll c1113tlr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff4332
noncomputable def c1113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfceff3bcce3c3bf0e33383ce
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trl.values = true := by
  decide +kernel
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trr.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 412788657
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0cc800e303bffd33f7cfd3ff4032
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfceff3bcce3c3bf0e33383ce
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 476788657
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3d0cc7f31f3f3ffcf0c40f1
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1115tll c1115tlr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383f20038c0efff4032f3f43fd3ff4332
noncomputable def c1115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fcce3c3bf0e33383ce
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trl.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trr.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 540788657
noncomputable def c1116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1116tll c1116tlr
noncomputable def c1116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff4332
noncomputable def c1116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfceff3bcce3c3bf0e33383ce
noncomputable def c1116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1116trl c1116trr
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116tll_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tll.values = true := by
  decide +kernel
theorem c1116tlr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tlr.values = true := by
  decide +kernel
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1116tll c1116tlr (by decide +kernel) c1116tll_closed c1116tlr_closed
theorem c1116trl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116trl.values = true := by
  decide +kernel
theorem c1116trr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116trr.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1116trl c1116trr (by decide +kernel) c1116trl_closed c1116trr_closed
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 604788657
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cfce333bcce0f3bfce
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 732788657
noncomputable def c1118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1118tll c1118tlr
noncomputable def c1118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff4332
noncomputable def c1118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfceff3bcce3c3bf0e33383ce
noncomputable def c1118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1118trl c1118trr
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118tll_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tll.values = true := by
  decide +kernel
theorem c1118tlr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tlr.values = true := by
  decide +kernel
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1118tll c1118tlr (by decide +kernel) c1118tll_closed c1118tlr_closed
theorem c1118trl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118trl.values = true := by
  decide +kernel
theorem c1118trr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118trr.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1118trl c1118trr (by decide +kernel) c1118trl_closed c1118trr_closed
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 796788657
noncomputable def c1119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f40f1fff3c31fcc7cf1
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1119tll c1119tlr
noncomputable def c1119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0cc800e303bffd33f7cfd3ff4032
noncomputable def c1119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f38fceff38cce3c3bf0e033bcce
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tll.values = true := by
  decide +kernel
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tlr.values = true := by
  decide +kernel
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trl.values = true := by
  decide +kernel
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trr.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 860788657
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff4332
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfceff3bcce3c3bf0e33383ce
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 1052788657
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83320038ffdfcf4cfdf3f7ffd
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f38fceff38cce0c38f0efc3bcce
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 1116788657
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83320038ffdfcf4cfdf3f7ffd
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f38fceff38cce0c38f0efc3bcce
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 1180788657
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1123tll c1123tlr
noncomputable def c1123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383323ff7ffd00c83f2
noncomputable def c1123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cc3cefc38ccef338fce
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123trl.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123trr.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 1244788657
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef038032f3f4ffdfff4332
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cc3cefc38ccef338fce
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1308948657
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03c3c00f103fc4f0fd0c0f033fc000c3f03000fc0f031
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 2588948657
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c30ce3c0f4f0fd0cf38f031003c4303c000c3f0300c3f003f1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 3869268657
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cf0fd00f0833ce3c0c400f1000c3f0300c0f000fd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 3870068657
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf380f0f00f08f0fd03ff40fc203cc4303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 3870228657
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc313fcc4303c0f0f0f031ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce03c3c03c203f0833ce000080c023c3f4fcfd3fff40f02
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 3870708657
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f0c33800f200fc833ce3c0f4f031003c4303c000c3f0300c3f0f0fd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 3871028657
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f700f13c3f4f031000c3f0300c0f000f1
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc803f230fc800f20c0c8f032fc0cb00f2
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1131tll c1131tlr
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3c3f0f3fc3c0f0f30c3fc30fc3c3c030f0003f000f3cf3830cecc33833cefcf3b030f
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 3871508657
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ffc3c0c4303c000c3f03003fc033fc
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce0ff3803f23c3f4f3fd3fff40ff2
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 3871668657
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03c3c0ff13c3f403f20cff0f031000c3f0300c0f000f1
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 3871828657
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03f203fc833ce3c0c400f1000c3f0300c0f0f0fd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 5212948657
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc30f00fc33f03f0cfc00f000c3c30c3c003c
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f73f13fc7ff103c70f1fff0c31f0c43f1
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff3bcce0f3b3ce033b0cef3f4ffdfff4cce
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f3c30c3f30f030f0c3cc0cf03fc0c3c3
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 5404948657
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3033f383cecf3bfce33f40f1c3c4c3c00c3c30f0c7cfd
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cf0f0c3f30ffc3c3c3cf0c0c33c0ff03c30c00f
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 5532948657
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152d5ebf40a9efdb9bc42a7bafb7320054817afd0000a0001230002b64648c00000000600a9280001800000d918600a9e8003bc4
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480038950001230ca04000475f2814f6e00016340548000281000198ebf400028e3a4fc000b98e93f00000003281
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14921680) c1137tll c1137tlr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9e800b75e0001afb64580028071726000adcc5c98054b731ee9000abd7da953dbebed5e5015201c7ba4054fdb98f5
noncomputable def c1137trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54b56ea77002801c74ec00a3731d3b015205ba9dca9a000bd3b0001f6c8c0c0000e2ea17000198ba85ca9a7dabd3b
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729873561438) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22814600857) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xbd7f31d0e3a6af405ebedcfdb26e6201c75f6fdab0016d9180018000), (unpackWindows 4 3 5 0x2a7a02a40028000), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14921680) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137trl.values = true := by
  decide +kernel
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137trr.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729873561438) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22814600857) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 5724948657
noncomputable def c1138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffdffc7c3dfcc40f1f3c7f3d
noncomputable def c1138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1138tll c1138tlr
noncomputable def c1138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c303ff38003f3383ce3f3b003
noncomputable def c1138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fcf0c00f030f0c30f0cc0f
noncomputable def c1138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1138trl c1138trr
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tll_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tll.values = true := by
  decide +kernel
theorem c1138tlr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tlr.values = true := by
  decide +kernel
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1138tll c1138tlr (by decide +kernel) c1138tll_closed c1138tlr_closed
theorem c1138trl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trl.values = true := by
  decide +kernel
theorem c1138trr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138trr.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1138trl c1138trr (by decide +kernel) c1138trl_closed c1138trr_closed
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 5852948657
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f003cc30ce0cf3803f33c0f4f031003c4303c000c3f0300c3f0f0fd
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 5916948657
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c7c3c00c3c3030f3cfc
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4c3df3c4ff1ffc7c3d
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f3bfce0ccc3cec338ccef33b3ce
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c3f3fccc0f3c3cf3f3
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 6044948657
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38cfdf3f43cef0c40f100c3c3030f30f1
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf33fccc0f3f0cc33300cf03330cf333
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f00f303fc0f3fcfff3f3cc3f3cfcc00f
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf3c3ff0f033fccf
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 6172948657
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ffc3c0c4303c000c3f03003fc033fc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c03f303fcc33ce3c3f4f3fd3fff43fce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 6236948657
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefff4ccef33bcfdf0f7f3d33f4ffd
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fcfcc30f3c3f0f3ff3833303cc3f3
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
