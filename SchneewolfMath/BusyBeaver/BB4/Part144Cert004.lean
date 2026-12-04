import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c399M : Machine 4 := unpackMachine4 4353508457
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc030303c3f020cc080f020000ccfcd00008cccd003c4c0cd30f340302
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 4417508457
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00cf02000cc030c0800230083cd03370cdcf37302
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4545508457
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c0f0333403020cc08c031003c43330000c330300c030c0cd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 4673508457
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c402tll c402tlr
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03f033fc0803330cf302f008302c0083cdcf340023008f02
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 4737508457
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303cf0f3fc03c0c333c0cff0330cccc030230337c002300c40030cc0c0300c003c43302
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3300), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4865508457
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f130cc4cf31003c4c0310f03030cc0f330cc31
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300230f34cfcd00008c0cd33034c30d33c34cccd
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f000cc0c330003c0f020f00803020cc083f02
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4929508457
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c0f0cc080f020fc08c3cd33f34c0cd33cc400f1333340302
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 4993508457
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0c0f033083f02003080c330cc08cfcd00c08cccd003c4c0cd30f340f02
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 5057508457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0c0f003cc3f02030cc03f30cc08cfcd00c08cccd003c4c0cd30f340f02
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 5185508457
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff030300f033c03f00cc333000c303030c0f30
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf13f330313c33f0c3333331
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08c02f008302c3343cdc03730d03373cd
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff00c303000f003300f303
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 5249508457
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c303003f0033c08003300c302cf34c02c33700dcc340cd0f37302
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 5313508457
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0020f373cd0008c02
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f303003cc030f08003c00c303
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 5377508457
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c00fcc0c0c30f0f00f
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 5505508457
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c73ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0c0f0cc083f0200c0ccccd30f3400f130cc4cf3130334cfcd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 5569508457
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330cccc03c30000c03030cc0c33c30
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43c0c000c73ff0cc3c33cf0ccfc0300c
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd0333400f1330c4c33133cc400cd
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c030303c0c3f0233f3403020cc080c03
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 5633508457
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030303c00030cc083f0200c0ccfcd00008cccd003c4c0cd30f340c02
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 5697508457
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f300c003c00c303cc08c020c083cd03370cdcf34f02
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5825508457
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c433f00ffc0300c0fcc030f0000c330300ccc03cf0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c0c3300ccc0f3300c0833020333403cd03f340f02
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 5889508457
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cdc03c430f1cc3c4c031f00c4300c000c330303c03000f1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fcf03f0c0f3303fcc0fc0cccc333ccc08f30200ccc0c0f
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 6017508457
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc33fc0b3023c08033f00b3cd300b0cdcc340cd0f34302
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f3fcc3f3cfcfff333cc0f3c3ccf330ccf333fccfcf3
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30ff03c30f3c3f0cf
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 6145508457
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0003c330f0033c33330000c33030cf0c33f30
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31300c4cc3130cc430cccffc0300c0f0303ccc
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f34c30d00fc4c00d33034cf0d
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00ccc0f330003c00330f00833020fc080c33
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 6209508457
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1ccc30c031003c7300c000c330300c030330c
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f03330303f3302333c4c0cd0cc080333
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 6273508457
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3302033080333300c400f1000c330300c030c0cd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 6337508457
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33303cf0f300cf0330c0b3023c08c33
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00fcfccff3003c30f
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 7681508457
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f020303cc3cd33f343302003c4c0cd330c4c33133cc4cccd
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 9089508457
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0cccc33f300c3c03c30000c03030cc0c33c30
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310c0303c0c000c43ff0cf3c033f0ccfc33ff0
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd00334c0cd33334cf3100cc4c33103cc400f1
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f020300c330203f34cfcd00c080f02
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 9153508457
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f03c0803020cc083f0230f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 9217508457
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0cf3c030f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3133cc40331030c4cc3130cc43c0c000c73ff0ccfc03ff00c030c031
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f020300c330233f34030203c0803cd30f340ccd00334c0cd333340fcd
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf00c3c0f0f0333c0fc30003c0cc303c0c00c300f0c0c0f
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 9345508457
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f0cc08cfcd00c083f023333400cd30334cf31330c4c331003c4c3cd
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 9409508457
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f0cc08cfcd00c083f023333400cd30334cf31330c4c331003c4c3cd
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9473508457
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0000c0c030cc08000200c083f0230f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 9537508457
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f0fc0803020cc08000330f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9665508457
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0fc080c3300c08c3cd33f3433020333400cd30334cf31330c4c331003c4cccd
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 9793508457
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc0c0f0cc08cfcd00c083f023333400cd30334cf31330c4c331003c4c3cd
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 9985508457
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c33f30003c330f00f0c33c30000c03030cc0c33330
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331000c4c031330c430cccffc0300c0f0303ccc
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd33c3400cd30334cc0d003c403f130034c30d
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0fc080c330003c030233f3430020f0083302
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 10049508457
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc0c0f0cc08cfcd00c083f023333400cd30334cf31330c4c331003c4c3cd
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10113508457
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c40031300c4300cccfc33ff00f03330f0cccc33f300f0c000300c0c33030cf0c33cf0
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f030cc03330030833020fc080cc233f34cccd30f3400cd33cc400f1303340302
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 10177508457
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c40031300c4300cccfc33ff00f03330f0cccc33f300f0c000300c0c33030cf0c33cf0
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f00fcc0ff3030cc33020fc0800f333f34cccd30f3400cd33cc400f1303340302
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 10305508457
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c73ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0000833020fc08cccd30f3400f130cc4cf3130334cfcd
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 10369508457
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003c003cc08f02c00cc02000b0020f3730d03370cdcf34302
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10433508457
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b0033008002c0083cd03370cdcf34302
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 10497508457
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c08003c00c302000b002300b302
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c00fcc0c0c30f0f00f
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 10625508457
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0000833020fc08cccd30f3400f130cc4cf3130334cfcd
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 10689508457
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0000c0c030cc08000200c083f0230f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 10753508457
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0000833020fc08cccd30f3400f130cc4cf3130334cfcd
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 10817508457
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b0033008002c0083cd03370cdcf34302
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10945508457
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0033030cc33020000803020fc08c3cd03334cccd00334c33133cc400f130334cfcd
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 11073508457
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3f020f0083302000cccfcd00008cccd003c4c0cd30f343002
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 11265508457
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0003c330f0cf3c33330000c33030cf0c33f30
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c00330003c33020000830020f0083f02
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 11329508457
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c0f0000833020fc08cccd30f3400f130cc4cf3130334cfcd
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 11393508457
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330303c0cc20fc0800c2000cccfcd00008cccd003c4c0cd30f343302
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 11457508457
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03330cc0f3cc08f02c008c020c08033
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f0fcf3f33fcf00f
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 11585508457
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0c0cc333000c303030c0f30
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7031fc30ccc3f33331
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c02f008302c3343cdc03730d03373cd
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cc03fc08003c00fc03
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 11649508457
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1ccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b00330083cdcf340cdc03730dc334302
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 11713508457
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b0033008002c0083cd03370cdcf34302
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 11777508457
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c00fcc0c0c30f0f00f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 11905508457
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303ccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 11969508457
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f0fc0803020cc08000330f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 12033508457
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0000833020fc08cccd30f3400f130cc4cf3130334cfcd
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 12097508457
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00cf02000cc030c0b3cd300b0cdcc340cd0f37302
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 12225508457
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f000cc0c330cc08cfcd00c083f0233334c0cd0333400f130cc4cf3100334c3cd
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 12353508457
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc373f1c0340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f003f00fc0cff0200ccc33cc0bc020c0b3cdc3343cd3008f02
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
