import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c489M : Machine 4 := unpackMachine4 1125789387
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c0d00c40cc0f303313f03cc00f03f000003c003303fc0
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83333fc83f2cfc8c3ec3c8f3203c8c323c37032ccc8cf2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1125813387
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf3e00ccf323c34c3230f80f10330031f300000f003f000030c0d
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1125821387
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33330f8f3e30c8c0d3c34f3203c40cc00c7f000003c00f30000d
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1125829387
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331ff000cc0f33f000303c000000c003c03cc0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83333fc803e30f8c323cc8f0d0034c0d00c8cf2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1125853387
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83333cc8f3d30c8c3e03c40cc00c7f000003c00f300c3d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1125893387
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83333cc8f3d30c8c3e03c40cc00c7f000003c00f300c3d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 3688965387
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7f031303c7c0f1fc33000310000000cc3c330f031
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30ffc0f8333e0c0cbf032cc0f80333
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 8808965387
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a9dd26b900012724a0405a800b6b900000008a0405addd7734ab620000a040002dc9281016a775dcd00005dd2714016a7749cd0000000b71400000000402ad8800771400012749c5005ac9d7734
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae93a55c002baee9570000e93920cb56baeebca000005b920cb5680ee9472d5a03baf28002ba4eaa62d5a00022b8002800058a016b7749ae5b128000382000a05baa98b56ba4ebca
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24370816697) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5dd793ae775eee949d23ba4ebb9d27016e01dc002c0038000), (unpackWindows 5 3 5 0xb5ab625ab40028000), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24370816697) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 12648965387
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a0405bd21b764bb660000a0405b9ddb76400000000402ed980077140000002dc5005beddb764
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa05bae99b328000382000a000162805bedd4cc100014824a0405b800b6b9016e775330405bd214cc1
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48009857) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b920cb7cba90dd22df30a43748b7cbb6edd2000b0a42e98b7680009ae2df203bb748b7cc36edd2
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaea4297c002bb6ea5f000b0dba97c05b9dd483700010a4120c0006dd48170001485205cb7680eea4f
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61408387) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732498854) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1486f6ed9ddba429b750eea429075210db9db7016e01dc002c0038000), (unpackWindows 5 3 5 0xb7bb665bb40028000), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48009857) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61408387) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732498854) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 16488965387
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c7f0313c3c7f0cc0000000cc3c3300031
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfc333e0c0cbf032fc0f80333
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 21608965387
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab6f374dcd2adb9dd3734bb6e774dcd005acdd37340000002dc500004dd371400000000402ad88007714bb62001dc5005a9dd3734
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab6e774dae6edb80076b9016a002dae405a9dd36b90000b724a040004dc9281ab620000a06ed8800028100000008a06adb80076b9
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220099118900) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d5a03baf38002816eaa6000ae9baa98b5680008ae6c4a0000e08002800058a016b374dae6adbcdd36b9bb6f374dae5b76800089e
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b76ba6e9df6dda03ba71c002ba6e9d72d5ae9ba77c0003a6e4832d5ae9baf39b76ba6ebce000005b920cb5680ee9c7
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887236451278) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220048787129) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ba6774dd37016e01dc002c0038000), (unpackWindows 9 3 5 0x5db7ab6e02d6ed8d5b16dda5ab40028000), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220099118900) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887236451278) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220048787129) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2412165387
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130c8fcc00c43310330ccc00000c00f003cc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf8333f3c8ff23ccbf3233cbff2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 3692165387
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c400f1ccf30f3cc000c730cc3c33300cc0000000cc0c33033cc
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0c803f1c0fc4c3f1333c43cf1303c40cf1c33c73cf1
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe00ccf333e3ccf830fecc0f8f03e3c3cbf0f20c0f8333e
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fcfc3c0f0fc3c3ccf0f30c3c330f30ccc030fc0c3f330f
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4972165387
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80310cc40f133303cc00003c00330fcc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fff230f8f3ef3c83f2fcc80f233c8ff2
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 6252165387
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c8f32fcc8c323fc7ff1f0c80f1ff30031f3300000330ccc3f303f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c3f303cf0f3cfcfffef3f8ffefcf8c3ef0f8f3e33f8333
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 8812165387
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ccfff2fccbcf230fbc3203c4c323f300000330ccc00c4f32
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 10092165387
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ccfff2fccbcf230fbc3203c4c323f300000330ccc00c4f32
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 11372165387
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80310cc40f133303cc00000c00330fcc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf8333f3c8ff23ccbf3233cbff2
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 12652165387
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130c8fcc00000cc3330031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0330cccc3efccbcf2ffc8f3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 16492165387
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323fc4cf1f3c7ff100c4fccff30ccc00000ccf3300f1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc333f3fbffe0cffc3e3cfbff2fccbcf230fbf3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 17772165387
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f130c83cc00000cc3330fcc
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0cccff2fcc8cf2f3cbff2
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 21612165387
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80310cc40f133303cc00000c00330fcc
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf8333f3c8ff23ccbf3233cbff2
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 22892165387
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0ccfff2fccbcf230fbc3203c4c323f300000330ccc00c4f32
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 24172165387
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80310cc40f133303cc00003c00330fcc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf8333f3c8ff2fcc80f233cbff2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 25452165387
noncomputable def c513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fcc00c7ccc00000cc3330fcc
noncomputable def c513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3230cbc323ccbcf2
noncomputable def c513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c513tll c513tlr
noncomputable def c513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccffefcf8cfef3fbffe
noncomputable def c513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c513trl c513trr
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513tll_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tll.values = true := by
  decide +kernel
theorem c513tlr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tlr.values = true := by
  decide +kernel
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c513tll c513tlr (by decide +kernel) c513tll_closed c513tlr_closed
theorem c513trl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trl.values = true := by
  decide +kernel
theorem c513trr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trr.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c513trl c513trr (by decide +kernel) c513trl_closed c513trr_closed
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1135373387
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33370cc00c40f10c3330c000000cc0300cc
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3cfc330cccf333cf803330c8f3230f8c33
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 1135381387
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cdff3c7000dcf3c7ccf10f3c4fcf1c33c70031033c700cc0000000cc000c4ccf1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3f0cccf0f3c0ccff33e00cccc333cccf830320ccf8f3cd0cf3733cdfcf34f33e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 1135413387
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f34031000030c03300f1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc3330f8f3e00cc333
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1135421387
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3330f8f3e0cccc323334fcd03c400003300310c34f32
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1135429387
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833233343cd3f340310cc40cc00000c00f300f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fccccf3f3ccf3ef0ccc3e33c8ff20cf8333
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1135493387
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3330f8f3e0cccc3233f4ffd00c400003303cc03c4f32
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 194597427
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc3ff3cfcc3f0cfc0ff0c3cf0f00c00003c00c3000fc
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c00cc32f03403233c8f31fcc433100c7031ccc4c0d
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 3778597427
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf30cb03333cc0313034c3c0003c0003f00cd
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 16578597427
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4c0df3f0031c0c40fcc3f0c3c0003c00f0f0cfc
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcfff03333ccc323337ccdf0cbcf3
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 143429427
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 207429427
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c7ffc00c73fcf3f03fc3ff30fcf0f00fcc300000f0000c030f0cfc
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f038003c03bcf20038c0e30cbc0d00cbf31ccc4f313034cf2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 271429427
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 591429427
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 783429427
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef038033f0c800e3037c0d30cb00e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 847429427
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333034c3200380fc0003c0030f0031
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 911429427
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c703130340fc0003c0030f30fc
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfc0e003b00e3038033
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1103429427
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cc00ef034c32303bcf103c4cf103f0000f000c3c00c4c0d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1231429427
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc32003803303f00310003c0030f0c0d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 95429427
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 159429427
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 287429427
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 415429427
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 479429427
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 607429427
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33034c3200380fc0003c0030f0031
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 863429427
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333034c3200380fc0003c0030f0031
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 927429427
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330003800330c0cc00310c034303c00000f000003f03032
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 1247429427
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc32003803303f00310003c0030f0c0d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 175429427
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c033034c3200fb0fc00c4c3c0003c0003f3031
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 239429427
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3c0300cc00003c00fc03cc0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c7cfcfcf00fc33f03fc
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8c32ccc8f32fc34032f03430d3c37032
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03300fc033c0cc3ecfc8ff200fbc3e
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 303429427
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03c0f8c3200f8003c0c70fc00c4c3c0003c0003f0c0d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 815429427
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0030f00fc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03ef034c32f0c8c3e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 879429427
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03ef034c32f0c8c3e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 943429427
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3e30c803ef0f80313034c3c0003c0003f3c0d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 255429427
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33034c3200f80fc0003c0030f0031
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 447429427
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cc803e3c340313034c323cf3cc030f03000003c00fc000fc
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 639429427
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf323c34c3200f80313cf00fcf300000f003f0030f0c0d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 767429427
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33034c3200f80fc0003c0030f0031
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 831429427
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33034c3200f80fc0003c0030f0031
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1279429427
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3200f80f303f00310003c0030f0c0d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1282637427
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0d30c80fc0003c0030f0031
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 2562637427
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0d30c80fc0003c0030f0031
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 3970637427
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3310ff003103f0f3cfcf0cfc30f0cc0f303f000003c000303c3c
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33cb3323cc800330c8032c0c8f0df03430dfc34332
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4098637427
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40331003f030fc00ff030c00c0f3f00000000f00000300f03c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03c0c0300c0c00c3300c830323c034030d000c830f2
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4354637427
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3310ff003103f0f3cfcf0cfc30f0cc0f303f000003c000303c3c
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33cb3323cc800330c8032c0c8f0df03430dfc34332
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4610637427
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf300c3cf0f00c00003c00fc00cc0
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fff003130c43fc03f0cfcf3f0ffc
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c8f0d3037c0d0c37f0d
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303ccf2ccc8f32fccbcf2
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4738637427
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4d9000099541d734000b81a000130025592c000000095810000130085604000000000b4c5000000952d314000000000080004d9000002004d9640000202000130000192c
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4d900020e650001400002c2801d72cb81c350000085603934001300008e650000025601404000081581c1d1d734b2cb81a000072e056078000000002140401d700b81c35
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129523340468328) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x560707030001c85605ced735a2cb2cb820001400952e0800005603870300778b2e055c9735a0002cb8200040000254e804d00002153a0077802e055c9735a00b2cb82
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75cb815360c0007215817730001e05605dcc01d700854d831d734b2e0695c00072e071e5f00000008e413c75cd00021a571d73402e0695c001300839067
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32234805051) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408305360964386) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x2056021580b2e000b80b8150085400952cb2c02cb0002c0008000080000), (unpackWindows 6 3 6 0x136401d70004c75cd0001c0000), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129523340468328) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32234805051) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408305360964386) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 4994637427
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff000c00003c00fc00cc0
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200cb03230c8f0d3037c0d0c37f0d
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cff23cc80f233c8033
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 5058637427
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf303fc030f00c00003c00fc00cc0
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c7cfcfcf00fc33f03fc
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0c8c320ccbf0df03430d3c34032
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f333c8ff200cc3f3
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 5314637427
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c7ffc00c73fcf3f03fc3ff30fcf0f00fcc300000f0000c030f0cfc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0fc00fcf2000c00f30cbc0d00cbf31ccc4f313034cf2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 5634637427
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f003003cc0ff0c8cf2f03403230c8003
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 6274637427
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cf033003ccf2f3c8c323037c0d03c8ff2
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 7682637427
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0d30c80fc0003c0030f0031
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 8962637427
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0d30c80fc0003c0030f0031
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 10245837427
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c43fc33f3cfc00c4c3cf0f3c00000300003000fc
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f303bc0e003fc3233c80323037c0d30c800e
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 10249037427
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3c0f000fc0c3f000c000000f000fc000303c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c3c8000e0003c003200cc4300d3c0343032
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 10252237427
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3c0f000fc0c3f000c000000f000fc000303c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c3c8000e0003c003200cc4300d3c0343032
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 10261837427
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3c0f000fc0c3f000c000000f000fc000303c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c3c8000e0003c003200cc4300d3c0343032
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 10265037427
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3c0f000fc0c3f000c000000f000fc000303c
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c3c8000e0003c003200cc4300d3c0343032
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 10268237427
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cfc0ff003130f3c3c0003c0003000fc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0f33c800ef03403230c8c0e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 10281037427
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31f3f03fc00c7c3c03f00c00003c0030f0cfc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30fbc3e003fc3233c80323037c0d30c803e
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 10284237427
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3ef0f800ff0c8cf2f03403230c803e
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 10293837427
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e003cc0f33c803ef03403230c8c3e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 10300237427
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3c03f03c00003c000300c3c
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c0df0340310ff0ffcfff0331
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c576tll c576tlr
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cffef3f83fefff80fe30fbc3e3fc80f233c83f200f8cfe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 12034637427
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfc0ff0c3c0003c000303c3c
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303cc323037c0d00c8cf2
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 12674637427
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cff200cc00f30c80f20cc4c0df034cf2
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 14594637427
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40fc33f03fc0300c3c0000c00f003c3c
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc00300fcc3f00c8c320034c0df034cf2
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 15234637427
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c000000c000f000fc
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3fc803300fcc3203c8c0d0cc400df034cf2
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 15362637427
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc32f0c4c0df037c32
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 16642637427
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0d30c80fc0003c0030f0031
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18114637427
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3c0300cc00003c00fc03cc0
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037ffc00c4331f3f03fcfcf00fc33f0ffc
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc8f3200cb0320c34f0dfc34c32
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff0300fcc3f300fc03cfc8ff2000cf03
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 20482637427
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c0003c000303c3c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc320cc4c0df034cf2
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 21769037427
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c430f1000c4c031f00c400fc303f0303c00000f000cc0f3c0fc
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3c03bf00e000fc3032cc0c8300d3c3c7f0f1cc034300e
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21791437427
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8c0e03f00310003c0030f00f1
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 21797837427
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8c3e03f00310003c0030f00f1
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21801037427
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e8f2810000fa3ca040000002281016e001db12f1b80076c40000242ca04006800099c2dda0002672ed98000100000000004000d980001000000001da52376800099c
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb78890ba5d8de2242e976f1bbe8f8d1bc6eba3e34405bbe8f8d1000a242e97405b890b8d1bc6e242e344b76800244dbc6e000a284006800244d8dda000913405bae8f8d1
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561854625) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a174bbe2de285d2ef8b788048bae8de20000e280028048bae8de20122eba378be8fa5d000a0000e28002be8fa5d2de2ba3e976378ae8fa5d2de2fa3e974b78800038a
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f47d1f1ef1bd1f47c7bc6e01216dc05ba1747c7bc6e85d1f1c00051f4797000001216de378d1f4bbe000b47d2ef8b78d1f4bbe000085d1e5c05b80485b7
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437563239358) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719911517) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3e885d1f47ae8f121601200010000), (unpackWindows 9 3 5 0x5e37016f1bc4b78c6ed2dda00340028000), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561854625) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437563239358) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719911517) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21813837427
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8c3e03f00310003c0030f00f1
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 21823437427
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff33f8c3230f8ffe0fc403103c4c3c0003c0003f0c0d
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 23052237427
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03c003f003c00c0f0f03c00300c0c000000f000fc003c0c0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33313ccc40ffc000c403310cff0f3fc3c3f3f0fc00ff3f3fc
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3c83032003c830f2fc034003203cc4300d3c0370032
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff0ce000fc303f0033830ce00038c00ef0038f0ce
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 23055437427
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffcf3f03fcfff3c3c03f03c00003c0030f0cfc
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f333bccec0ffcf23fc80f2f034c3233c80ce
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 23068237427
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340310cc4c0d0ff0ffc03f0cfcf3f3ffc
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf23fc800e0cc8f32fc3403230c80f2
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff33803f30fc0ce0c38f0efc38cce
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 23071437427
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x220002a90008a9e7aa4046b253ea7011ad94fa9c046af63ea7000000098940000f3a625000029e71000000000040011a80001000000c79c40011a894fa9c
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d6a012b2f235a8a4acbcad72253ecc2b5cc94fb30ad73653ecc2b5cda52928ad72fb4a4a2b5c8a52928ad72000a4a2b5c8052928ad73294a4a2b5ca9f6928
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2334030500) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d6afb4959635aa9f65658d6a294959635aca525658d6b69495940003ce22810022000955635aa9eccbc8d6b692b2f235abecacbc00000008a0635a8052565
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46b6929f5c11abeca7d70000a7b1f1c11a8a4a7d7046b2929f5c008c94f6560023653d958002a9e748a0000f63ce08002800048a000ac79d228000004a7c7
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9761666) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429552995516) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x53ecfb4ad294a5214a40149ec7d94f929e253d4f63ecab4952928525004a63cea79c0010000), (unpackWindows 4 3 5 0x8d6a08d40088000), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2334030500) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9761666) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429552995516) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 23077837427
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe00fccf23fc8c323037c0d03c80fe
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 23081037427
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe00fccf23fc8c323037c0d03c80fe
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 23084237427
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c0dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00fcff230f80f230cbc3233cbc3e
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 23087437427
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe00fccf23fc8c323037c0d03c80fe
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 23093837427
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe00fccf23fc8c323037c0d03c80fe
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 23100237427
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c0dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffff83fe3ff803f33f8ff203f8cf230c80f20fcbcfe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 23103437427
noncomputable def c601tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x220002a9011a894fa9c046b253ea7011abdafa9c0000d79c40000000098940000000040011a80001000000a79c4000003ce9894
noncomputable def c601tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337cca52928ad72294a4a337c8a52928ad73294a4a2b5c80529280022d79ea92b5c8002928cdf2000a4a337c8052928
noncomputable def c601tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2325641892) c601tlll c601tllr
noncomputable def c601tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x235a8a4acbc8d6a012b2f2b9b804acbcbe6e012b2f2b5cbdafbb4cdf2253eed2b5cc94fbb4cdf3253eed337cbdafbb4
noncomputable def c601tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9bb5edcbcae6ea7b72f2f9ba9edcbc8d6ad7b72f2f9bca4acbcbe6e292b2f235aca4acbcae6f292b2f235aa9edcbc
noncomputable def c601tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996690005180) c601tlrl c601tlrr
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979777543092) c601tll c601tlr
noncomputable def c601trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d6b294959635a8a52565ae6e2949596f9b8a525658d6a0149596b9b805256500000008a040003ce228100220009556f9b8052565
noncomputable def c601trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x235ac94f6e6000ad79d228008c94f6d60022f6bdb58002800048abe6f2949594000094f3820000f6bce08002a9e748a
noncomputable def c601trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996757144933) c601trll c601trlr
noncomputable def c601trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11aca4a7d70000a7b5f1c00035ed7c7046a2929f5ef9bbdaf6e6be6f253db9a35abdaf6e6ae6ef6bdb98000004a7c7
noncomputable def c601trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337cb5ed7dfad72a7b5f7f37ca9ed7dfad72d7b5f7eb5cca4a7df046ad7b5f5eb5c8a4a7dfcdf22929f7f37cca4a7df
noncomputable def c601trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75876980695) c601trrl c601trrr
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996756084454) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271613668540) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1294852900527b5f253c4a7b5ed53db2928525004a6bcea79c0010000), (unpackWindows 8 3 5 0xcdf35ae6f9bd7378d6a08d40088000), c601t⟩
theorem c601tlll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlll.values = true := by
  decide +kernel
theorem c601tllr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tllr.values = true := by
  decide +kernel
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2325641892) c601tlll c601tllr (by decide +kernel) c601tlll_closed c601tllr_closed
theorem c601tlrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrl.values = true := by
  decide +kernel
theorem c601tlrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrr.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996690005180) c601tlrl c601tlrr (by decide +kernel) c601tlrl_closed c601tlrr_closed
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979777543092) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trll.values = true := by
  decide +kernel
theorem c601trlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trlr.values = true := by
  decide +kernel
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996757144933) c601trll c601trlr (by decide +kernel) c601trll_closed c601trlr_closed
theorem c601trrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrl.values = true := by
  decide +kernel
theorem c601trrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrr.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75876980695) c601trrl c601trrr (by decide +kernel) c601trrl_closed c601trrr_closed
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996756084454) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271613668540) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 24450637427
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0d30c800303f00310003c0030f000d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 24834637427
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f00c00003c00fc03cc0
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfff00310cc43fc03f0cfcf3f0ffc
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333c8ff2030c3323c37f0d30c8f32
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
