import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c0M : Machine 4 := unpackMachine4 723463287
noncomputable def c0tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc003c003f000c30003000000030000f0003300
noncomputable def c0tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc40c310f0c400310ff00000c030303031
noncomputable def c0tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c0tll c0tlr
noncomputable def c0trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf40c3d00cf43ff10c3c43cf10cfc4003d
noncomputable def c0trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0c3300ccc0fce003380cce00f380033
noncomputable def c0tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c0trl c0trr
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c0t⟩
theorem c0tll_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tll.values = true := by
  decide +kernel
theorem c0tlr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tlr.values = true := by
  decide +kernel
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c0tll c0tlr (by decide +kernel) c0tll_closed c0tlr_closed
theorem c0trl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0trl.values = true := by
  decide +kernel
theorem c0trr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0trr.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c0trl c0trr (by decide +kernel) c0trl_closed c0trr_closed
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 726663287
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc433310c0c7330c000c7303100c30300ccc033300000000300000030330c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003cc0033300ccc0f30333800ce3033800c2000f4c03d03308ccce
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 729863287
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c03300ccc00003000c0000003000cc000c0c0
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc7303100cc4003100c30330cccc303031
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33800c2033083302000f4c03d00c0b3302
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc03303338ccce000cc00f3
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 723471287
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3300f00c30030000030003003300
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c730cc030c0c0c30f0c
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f02030b33d00f703d0cf4c02
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf033033b0ce00cc333
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 726671287
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300cc300cc0003330000030003000f00
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4c310cc40310c3330c3c33031
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f02030b33d00f703d0cf4c02
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf033033b0ce00cc333
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 729871287
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03030c0330330000030003000f00
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331c0c4c310cc4f0c303030ccc30031
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c0b3023c0b33d00f703d0cf4c02
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc03333080cec33b033
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 733071287
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0030003100033000c3003330c03c300300000000c0000c303f0c0
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d3ccf4c33df0cf4333dc00f4033d0c0c73031000f7033d
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcec033b30c23c30bf0c23030bc0c20c00800c2c030830c2
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccfc3330cccf333300ccf0333f03380033c00ccc333
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 704295287
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30330c0c0333cc000033300c0330030c0cc3033000000003000003003cc0
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003cc0033300ccc0f300308033d30cf4003d000c40331300f40cc2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1984303287
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 3264303287
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4544303287
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c20f0803103c400c0000c00033003d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 5824303287
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 8384303287
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 9664303287
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 10944303287
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c20f0803103c400c0000c00033003d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 12224303287
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03d03083c203300310000c0000300f1
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 14784303287
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 18624303287
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d00f4c3d03f40f10f3003100300003003c0003303f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0cc3c2fff40c200ccc3f
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 22464303287
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 23744303287
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 704319287
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4031c0c403dc030c0c0000c000033c0c
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc033c308cc2f30b033
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 22540967287
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080ce00c4c31000000c03300f1
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 787367287
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc430f1030c43c310ccc40c0c000c40f00000000300000303031
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc0fce000cc0c33003380cce0cfc43ff10030803ce
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 790575287
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc0cc20c03400c20033800310c0c4000c00000c00000c300331
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 790583287
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc4c3310c0c70031300c4033130c30030cc0c33000c00000000c300300031
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3000cc00cec033b0033333080cc2c3308c0c20030b00c20c3083cc2
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 790591287
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33100cc70331300c40031c00c43031c0c30c00c00c30000c000030000c0030c30c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3c00cc00f3c03383cc2003380033c330830c20330b00c23000800c230308ccc2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 790599287
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034330d0ccc733310c0343031cc0c4030c00000000c000c40331
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3300cc00f3303cc0cce3333800ce003080cc2303380033
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 790615287
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3133c4ff100c4c31000000c0c30331
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc0ce3334fcd03083ce
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 790623287
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3034f3133c4ff100c4c31000000c0c30331
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f303080ce3c34ccd3f343ce
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 790631287
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c34f3133c4ff100c4c31000000c0c30331
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c380ce3f340c200383ce
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 790655287
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003cc0cc20c0f400c20033800310c0c4000c00000f00000c300331
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 790663287
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f4ff133c7cf1ffc4f31f0c433100c4000003030c30c7f31
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cffce0f38fce00cccce03080ce3ff7f3d33f7cfdfff7cce
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 790671287
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c33000c00003c00000030c00c
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4c3310c0f40331c00c430313c0c70331
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c32tll c32tlr
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003cc30ce0033b00ce000ccccc20330b0cc230308f0020030b00c20c3083cc2
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0ccc00), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 790679287
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf403310c0f7f03d000c4303100000000c00c33f031
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3ccf033fc0cc00f33c33bf0ce003080cc2003380033
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 790711287
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f3133c4ff100c4c31000000c0c30331
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc0ce33f4ffd03083ce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 793775287
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300338003300308300d00c080cc20c0c4030c000c400c000000c000000300331
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 793783287
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c30c00c00c30000c0000000c0c0303000c
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc037033130cc43031000c70031300c40331
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c36tll c36tlr
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003cf00ce0f30800ce000cf0cc20c3080cc2c030b030230c0800c230308ccc2
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 793791287
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030cc0030c00c00c3300c000003000000300000c
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc037033130cc43031000c70031300c40331
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3308c0c20c30800c200c0b030230c0b00c2
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf0033003cf00ce333083cc2003380033
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 793799287
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc34300dcc0343331cc0c40331cccc4003100030030c03300000000300c0c0333003031
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf3303cc0cf3300ccccce000cc00f3303380cc20033b330200c083302003080cce
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 793815287
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4c310cc4f31003030c00000c00f00031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3ce00cc3330c080c23c34ccd3f340ce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 793823287
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc400d0cc4f3133c430c00c43c000000c00030c31
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30f380330ccc3020308ccd0c34f0d3f340ce
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 793831287
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff13034f3130c433133c400c0c300c000003000f00031
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc03303383ce0ccc0c200380023334fcd0c0830e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 793855287
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300338003300308303d00c080cc20c0c4030c000c400c000000f000000300331
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 793863287
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c310f0000c0000300030030c
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d3cf7f3d3fc7ff1fcc4cf1f3c4c3d
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0c080c23ff7ffd000800e
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f38fce0338ccef33bfce
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 793871287
noncomputable def c44tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1849d68e5c00060015a3970001849468e5c00061751a3970000600008e140000000000800b446000002002d17800002020b45e00000820
noncomputable def c44tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x183025dd6a00060c09275a8001830849d6a00060c09751a800063000056a00060c09251a800183084946a00060c21751a80
noncomputable def c44tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104653557340) c44tlll c44tllr
noncomputable def c44tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x185dd6973100061251a5cc400185d46973100061275a5cc4e2d10000971918e2c0000140400000000850160e2c00004454000600569731
noncomputable def c44tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x38b4400085de5838b0025d17560e2c021745d5838b0024917560e2c02127545838b0025dd5160e2c02177545838b00849175
noncomputable def c44tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426108002803025) c44tlrl c44tlrr
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6649170844288) c44tll c44tlr
noncomputable def c44trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x60e2127602e0183825d480b8060e2175202e01838249d80b8060e0925202e0000000851808000015a5d81a00638000580b8060e2125202e
noncomputable def c44trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x60e2c0212511800185dd80c3a60e2c0092511800185d480c3a0183885dd80b8000600580c3a00061252030e8001849d80c3a
noncomputable def c44trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6657358127150) c44trll c44trlr
noncomputable def c44trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x63800002c2c000051a5d86200001d6976188e2d10000925e60e2c02175118e2d100009e4a38b4400087928e2d10002125e
noncomputable def c44trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x183885dd2dac060e21274b6b0183825dd2dac060e21750b6b0183824942dac060e21250b6b0183825d42dac060e09274b6b
noncomputable def c44trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6657199393643) c44trrl c44trrr
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426108002882630) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 249387276043778) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x85dd09774849d09275775a49d69751a49468015a0085c00972175025d4212502494008480092000200005000080000), (unpackWindows 7 3 6 0x1838b44060e00639838b000180000), c44t⟩
theorem c44tlll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlll.values = true := by
  decide +kernel
theorem c44tllr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tllr.values = true := by
  decide +kernel
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104653557340) c44tlll c44tllr (by decide +kernel) c44tlll_closed c44tllr_closed
theorem c44tlrl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlrl.values = true := by
  decide +kernel
theorem c44tlrr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlrr.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426108002803025) c44tlrl c44tlrr (by decide +kernel) c44tlrl_closed c44tlrr_closed
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6649170844288) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trll.values = true := by
  decide +kernel
theorem c44trlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trlr.values = true := by
  decide +kernel
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6657358127150) c44trll c44trlr (by decide +kernel) c44trll_closed c44trlr_closed
theorem c44trrl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trrl.values = true := by
  decide +kernel
theorem c44trrr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trrr.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6657199393643) c44trrl c44trrr (by decide +kernel) c44trrl_closed c44trrr_closed
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426108002882630) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 249387276043778) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 793879287
noncomputable def c45tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5992f6f1e01666fdbc7805992f4b1e01666fd2c7805985f6f1e000b7b78754019800171e000b00b8754000000004000030002714002de961d5016617d2c78
noncomputable def c45tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c7a02fb727b1e80bedc9002de962ac400b7b78ab1b39602fb72571e8000895ec7a00022540000002281ec520000a04ce58000281b396000225400300b8ab1
noncomputable def c45tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586050892417) c45tlll c45tllr
noncomputable def c45tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec7be97a3b6ce5fb7e8edec7a02fa3b6ce5fa5e8ed5c7be97a3b7b1efb7edc9b39602fa3b6ce5fb7edc95c7be97b727b1efa5edc95c7bedfb72571e80be8ed
noncomputable def c45tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16717dbf2e059d2f6fcb816717d2f2e059d2f4bcb81676fd2f2e72e20017c9a3d88005f26ec7bedfa3b4000004530200005c56c680670005f2e
noncomputable def c45tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1588864739565) c45tlrl c45tlrr
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3085391228361) c45tll c45tlr
noncomputable def c45trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c7bedfa51bb1efb7e9465c7be97a51bb1efa5e946b397edfa51971e80be946ec7a02fa51800b7b7e63a000c02f98e800b7a5e63ab39602fa51ace5fa5e946
noncomputable def c45trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8f632f6fdd9cb8efdbf7672e25f6fdda3d897dbf7672e32f6fdda3d8cbd2f7672e3bf4bdda3d897d2f760001bc56d69cb897d2f7672e32f4bdda3d8efd2f76
noncomputable def c45trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78732122) c45trll c45trlr
noncomputable def c45trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e20017bee3d88005efb059c5f6d78c1674bdb5e3059dbf6d78c16717d25e3059d2f4978c067000058b72e2000120e3d88000483059c001578c1676fd25e3
noncomputable def c45trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb8efdbefb8f63bf6fbee3d897dbefb72e32f6fbee3d8cbdbefb72e3bf4bbee3d8efd2efb8f625f4bbedcb8cbd2efb8f632f4bbedcb897dbefb
noncomputable def c45trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973696671483) c45trrl c45trrr
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2463415254902) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96485621550) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1edfbd2f00bedfb72f6cbedfb78f4b002e37e94bd22fa400140010000), (unpackWindows 10 3 5 0x3b1eae3d002d1ec5cb882ce019d672c0030000), c45t⟩
theorem c45tlll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlll.values = true := by
  decide +kernel
theorem c45tllr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tllr.values = true := by
  decide +kernel
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586050892417) c45tlll c45tllr (by decide +kernel) c45tlll_closed c45tllr_closed
theorem c45tlrl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlrl.values = true := by
  decide +kernel
theorem c45tlrr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlrr.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1588864739565) c45tlrl c45tlrr (by decide +kernel) c45tlrl_closed c45tlrr_closed
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3085391228361) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trll.values = true := by
  decide +kernel
theorem c45trlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trlr.values = true := by
  decide +kernel
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78732122) c45trll c45trlr (by decide +kernel) c45trll_closed c45trlr_closed
theorem c45trrl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trrl.values = true := by
  decide +kernel
theorem c45trrr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trrr.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973696671483) c45trrl c45trrr (by decide +kernel) c45trrl_closed c45trrr_closed
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2463415254902) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96485621550) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 793911287
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4c310cc4f31003030c00000c00f00031
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3ce00cc3330c080c23cf4cfd3ff40ce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 819375287
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33000c30030c3c00000003c0c0f00000c
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc70f3133cc4303133c300031c00c40f31
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c47tll c47tlr
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003300fcf0cfec03f80cfe000cc3cc2c3308ccc2303083ccd0030b00c20330800fe
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 819383287
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x172ca993397600000815939760000081572ed000000281b49c900000281019cb000002810000000002281339720172c75472ed2000b9638000060172c7540000600002714000000000010072ed20000071400006000b9638939720172c754
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x72e4e000b95b3000ce0000058b000ce000b95b35c9cb2e59595a9397600005942019cb2e59595a5da4e00000483000ce00005cae000002e5953025da4e00005ca65c9cb00005b65939760172cac9019cb00005b6500000000453023397600005942
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 907603923356361) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xb90172c000050000200000), (unpackWindows 12 4 5 0x939763397672ed293972339725da4e72e4e000ce5c9cb019cb0000600000), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 3) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 3) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 3) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 907603923356361) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 819391287
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc00fe000cc0cc20c33400c2300f80f31000c430310003000000c30003c003c30030d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 819415287
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc43313cc4cf10c3003100003c00030c31
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f303080fe3c34ccd3f343fe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 819423287
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff100343313cc4cf10c3003100003c00030c31
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fe00cc3333f340c20c34f0d33340fe
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 819431287
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc4c0d0cc4f3133c430c00c43c000000c00030c31
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fe00cc33300f833e3334fcd03080fe
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 819455287
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303103c3000310c0c4000c0000003c03cf00f00c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f03f80033f00cc0cc20fcf430fd0030800fe
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 819511287
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc43313cc4cf10c3003100003c00030c31
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f303080fe3cf4cfd3ff43fe
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 2102567287
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3c203f800f0fc403130c40cc000000c0f300c2
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 4662567287
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230c40f10fc43cc000000c0330031
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fe0f0803e03f8033
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 5942567287
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3c203f800f0fc403130c40cc000000c0f300c2
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 8502567287
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc430f10f3c43331030c43c310fcc4003100f300fcc00030000000c000f00030303031
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c0f33030cc03330033c0ffe033f803fe03f080ff10ffc400c2003f80033
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 12342567287
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4cf10fc43cc000000c0330031
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0330f080fe0ff8333
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14902567287
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ba756ddcd26e980b5734002156ddcd20e9d5b7734000c0009c5000800b5734000000004020e980007149ba60001c520e980b5734
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83a756ddae60e980b56b99ba602d5ae400855b76b933960000a04000000228183a776ddcd26e9ddb77349b920000a0400300b56b9
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245752628) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x74dc5ab6f380670005aae0000dbb610810716adbce00000114c0800016ad81a002176ddae60e9ddb76b99ba776ddae5d370005aa6
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d3736ed9df041c5ab677dd3716ad9df041cdbb677c10700059d774dcdbb6f39d370000483019c000162dd3700059d7
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70656121806) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674109675193) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6f56dc05ab6ed2d5a00140010000), (unpackWindows 8 3 5 0x9ba7074c0083a6e041c03380030000), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245752628) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70656121806) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674109675193) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 22582567287
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff03f80c20f0803303c403130c40cc000000c0f303f1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 23862567287
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc3c203f803f0fc403130c40cc000000c0f300c2
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 2105767287
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 3385767287
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 4665767287
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0c20f080fe00c4c31000000c0330002
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 5945767287
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 8505767287
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 9785767287
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 11065767287
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0c20f080fe00c4c31000000c0330002
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 12345767287
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300c4c31000000c03300c2
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 16185767287
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c203f803300c4c31000000c03300c2
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 17465767287
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03083c203f803130c400c00030000330c02
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 18745767287
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0ff80fe03083c233f803130c40cc000000c0f33c31
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc33fff8033f0cfc3f
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 22585767287
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080fe00c4c31000000c03300f1
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 23865767287
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c203f803300c4c31000000c03300c2
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 828975287
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc230c4ccdf334031000000cc033031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0fe330bcc203f8033
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 828983287
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b00d3337ccd00c7031000000cc030c31
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0fe330bcc203f8033
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 828991287
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c23337ccdc00b03130c700c000000c00c7c0d
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f3c3f8033f30b03e03f8cf3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 829023287
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034cf13fc400d00c4c31000000c0c30f31
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f303080fe3c34ccd3f343fe
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 829055287
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308c3133f7cfdf030031000000cc033031
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3f8033330bcc203fb033
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 838695287
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33000c3003300c000000c00000300000c
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc40331c0cc4c03130c300031c00c43031
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c81tll c81tlr
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003cf00ce0c03800ce000ccccc20330b0cc23030830020030b00c20c3083cc2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 8524967287
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2033803300c4c3100030000030c02
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 21324967287
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300b3313cc4c3100c70310cc430c003300c0300000c003300c30330c
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fc3cc03fcccf0330ccc0f3c338f0e0338cc2030b0c23038033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 851367287
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000c30030c0c033300000c00c03030000000c00033000c300
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c310ccc40c31c30c4cc31000c70031c3030cc0c30c303031
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e003383cc20c0383c0ec0308c0c20f00833020030830c2
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc0333c0ccf00f3c00cc0c330333b0cce000cf0c33
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xccc00), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 854575287
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc7331c0c730c00c4c31c0330c000303000003000cc0030c
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3c338f0e033803333080c2c308c02003700d3c08c0e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 854583287
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c034c020308c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 854591287
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031cc3003130c700cc30000ccc00000c000300030030c
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cc3330338c0e3c3b0cec308f020308c02c0340020c08cc2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 854599287
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c034c020308c0e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 854615287
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc7331c0c730c00c4c31c0330c00030c000003000cc0030c
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3c338f0e033803333080c2c308c02003700d3c08c0e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 854623287
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c034c020308c0e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 854631287
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf310cc7331c0c730c00c4c31c0330c000303000003000cc0030c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cc3330338c0e3c3b0cec308f02030b002c0340023008cc2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 854639287
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300338003303308300200308300e00cc400310c0c4000c00000c00000c30000d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 854655287
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333130c433100c430ccc330310030f00c300c000003000cc0300c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3c338f0e033803333080c2c308c0200f703d3c08c0e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 854663287
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c0f4c020308c0e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 854671287
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c0f4c020308c0e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 854679287
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31cc30031c0c400cc0333000003000c30030c
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7c3d0cf733d00f703dccc4f31fcc4c3d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc380ce303bc0e3c3b0c2330bf02f008f02030bcc2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f330cfc33333bcce00cc333
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
