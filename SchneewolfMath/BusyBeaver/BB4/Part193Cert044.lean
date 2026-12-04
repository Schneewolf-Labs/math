import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4687M : Machine 4 := unpackMachine4 3969815497
noncomputable def c4687tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x5a7d4ce22200e2c18e22205a7c18e22200e2d4ce2220001c0031614001ca03161400000000600101c00006000001194060000008921a1c
noncomputable def c4687tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x5b0dbc676b810767187a8c3af48a6b2b43af5dccb2b41622bc44a743e22bc44a747ab4a033e5c003471846680036718466810747187a8c
noncomputable def c4687tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8432094756444) c4687tlll c4687tllr
noncomputable def c4687tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1095f5053503ad643eaf287b6471883487b6671883485ce67186ef85ce63486ef87ab682986cc10760aa6af45ce47186ef83ad4c3eaf28
noncomputable def c4687tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xb34818e30457a800032e397a80a032e391a6818e3045001c711242d001e711242d0000a030a0116200031c1d3e200031c1d0000c232835
noncomputable def c4687tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c4687tlrl c4687tlrr
noncomputable def c4687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8479931138752) c4687tll c4687tlr
noncomputable def c4687trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x6b287187d0586b8c378ce586ba4378ce5b2c1bc690ed16228299c953e228299c95b3494ce30457ab47114c7d7ab67114c7d1075f5788d5
noncomputable def c4687trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1850e023af6441556516200000e023e200000e024b50c3ea15d4b5243ea15d6b2a3487d057ab633b990d7a8282967393af4c415565
noncomputable def c4687trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7364377345285) c4687trll c4687trlr
noncomputable def c4687trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x34711344b5a7c000100f0e2d194100f5a7d194100f86b8c3e734286ba43e73423e20c233a523af41975a823af54b35a820e2c000100f
noncomputable def c4687trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x7b6633b61333ad4c4194ab3ad644194ab1095f57a9137b66711a49b3af418e40633af54ce40637b64711a49b5b0df505ca7
noncomputable def c4687trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14614082635) c4687trrl c4687trrr
noncomputable def c4687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1520622058066) c4687trl c4687trr
noncomputable def c4687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1814972739653) c4687tl c4687tr
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 2 7 0x1f577d414ce8d21bc69104c4190f8c3e8cee43730de829308e7181c611949c447110638a03000c000), (unpackWindows 15 2 7 0x1ed95b0cebd3ad61ae7ab44255a7c41d003438b3e20588001c000), c4687t⟩
theorem c4687tlll_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tlll.values = true := by
  decide +kernel
theorem c4687tllr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tllr.values = true := by
  decide +kernel
theorem c4687tll_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8432094756444) c4687tlll c4687tllr (by decide +kernel) c4687tlll_closed c4687tllr_closed
theorem c4687tlrl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tlrl.values = true := by
  decide +kernel
theorem c4687tlrr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tlrr.values = true := by
  decide +kernel
theorem c4687tlr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c4687tlrl c4687tlrr (by decide +kernel) c4687tlrl_closed c4687tlrr_closed
theorem c4687tl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8479931138752) c4687tll c4687tlr (by decide +kernel) c4687tll_closed c4687tlr_closed
theorem c4687trll_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trll.values = true := by
  decide +kernel
theorem c4687trlr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trlr.values = true := by
  decide +kernel
theorem c4687trl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7364377345285) c4687trll c4687trlr (by decide +kernel) c4687trll_closed c4687trlr_closed
theorem c4687trrl_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trrl.values = true := by
  decide +kernel
theorem c4687trrr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trrr.values = true := by
  decide +kernel
theorem c4687trr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14614082635) c4687trrl c4687trrr (by decide +kernel) c4687trrl_closed c4687trrr_closed
theorem c4687tr_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1520622058066) c4687trl c4687trr (by decide +kernel) c4687trl_closed c4687trr_closed
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1814972739653) c4687tl c4687tr (by decide +kernel) c4687tl_closed c4687tr_closed
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 4097815497
noncomputable def c4688tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38f1b74501e201e36c000000032813c58000f0740038003894000000006022c38000180a3260001630000636eb9c
noncomputable def c4688tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17a007866f64d6000100c078800060f002e3c6e8ed684000040300000194e0af4600039e24210000100e6b40000403
noncomputable def c4688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036697731970) c4688tl c4688tr
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e3601e00018000), (unpackWindows 12 3 5 0x2e0bd28c980f1bd1878b1935cd685a1084200038000), c4688t⟩
theorem c4688tl_closed : every (GhostNGram.checkLocal c4688M c4688S 2) c4688tl.values = true := by
  decide +kernel
theorem c4688tr_closed : every (GhostNGram.checkLocal c4688M c4688S 2) c4688tr.values = true := by
  decide +kernel
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 2) c4688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036697731970) c4688tl c4688tr (by decide +kernel) c4688tl_closed c4688tr_closed
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 4225815497
noncomputable def c4689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03343ccd0f3f3333c0c3f000f1f0cf3303c00cf0f330000c330300c0f0333c
noncomputable def c4689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3cc3f3cc33c30c3cc33f30cf0030c30fccf2f00cbc0f200fcb30c3
noncomputable def c4689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c4689tl c4689tr
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3f00), c4689t⟩
theorem c4689tl_closed : every (GhostNGram.checkLocal c4689M c4689S 2) c4689tl.values = true := by
  decide +kernel
theorem c4689tr_closed : every (GhostNGram.checkLocal c4689M c4689S 2) c4689tr.values = true := by
  decide +kernel
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 2) c4689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c4689tl c4689tr (by decide +kernel) c4689tl_closed c4689tr_closed
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 4289815497
noncomputable def c4690tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000414328101db9bd3281a878e99bc06a1f7a66f00003c14369400014caa670000660a18000000000601a838000180000e000da500768074ca0
noncomputable def c4690tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x263a660ac009de9982b3b514cc1ea8076800040f01db982903ced4000038200000194e08ed45337a3d000e3a654d4003de9953500014cc15340002865382
noncomputable def c4690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018981005853) c4690tl c4690tr
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4c8e99a66f9bd003a5330cc15050c0018000), (unpackWindows 4 3 5 0x1da76a00038000), c4690t⟩
theorem c4690tl_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tl.values = true := by
  decide +kernel
theorem c4690tr_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tr.values = true := by
  decide +kernel
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018981005853) c4690tl c4690tr (by decide +kernel) c4690tl_closed c4690tr_closed
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 4417815497
noncomputable def c4691tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xffd7e653b0e800058c000e000e6500038f5f994ec3a00006026ca800058c000000006026c38000180ac3a0000602b0e800058c
noncomputable def c4691tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac3bafebf000006bfafc09b2bafebf0010eebfafc0043a01ebf02b0e807afc001e601ebec0079ebfafb09b2a01ebf03b0e807afc0
noncomputable def c4691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 113175708) c4691tlll c4691tllr
noncomputable def c4691tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fd7ca06b0eebfa5fcec3bafe97f00000003281ec3a01e97f26caebfa5fc9b2a01e97f010e807a5fcac3a01e97f010eebfa5fc
noncomputable def c4691tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21fd7f5d40080f5fd7565603d7f5d61d80f5fd753cd9fd7f5559580003d75000e3d7dd34003ff5f74d3cd83d7f5561d80003d75
noncomputable def c4691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045287681309) c4691tlrl c4691tlrr
noncomputable def c4691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4058454667200) c4691tll c4691tlr
noncomputable def c4691trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65603d7fb699580003eda8760000fb680080f5feda0001af94e099580000ea28761fd7f5d4f36000038200000194e0a1d80000ea2
noncomputable def c4691trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b2a00220bd95580004038756000100c079800060f3cd8000eba8f360f5faea0021fd7fb699587f5feda8761fd7fb68f367f5faea
noncomputable def c4691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2325740912346) c4691trll c4691trlr
noncomputable def c4691trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xec3bafda0be6caebf682f043bafda0beb0eebf682f043a01da0beb0e807682fac3a00220bfb0e800882f9b2a01da0bfb0e807682f
noncomputable def c4691trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e7afe99fd955ff5fb6b8757fd7edac079807a67f8756000edad9558f5fb6b0033fd7ecec0006bf68676556000edae1d58f5fb6b
noncomputable def c4691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3371563835) c4691trrl c4691trrr
noncomputable def c4691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72611825711) c4691trl c4691trr
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741742800245) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3faf8f5fd7f401e80018000), (unpackWindows 11 3 5 0x1d876b0e821d9b2a03ce1d832b0002079b00038000), c4691t⟩
theorem c4691tlll_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlll.values = true := by
  decide +kernel
theorem c4691tllr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tllr.values = true := by
  decide +kernel
theorem c4691tll_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 113175708) c4691tlll c4691tllr (by decide +kernel) c4691tlll_closed c4691tllr_closed
theorem c4691tlrl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlrl.values = true := by
  decide +kernel
theorem c4691tlrr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlrr.values = true := by
  decide +kernel
theorem c4691tlr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045287681309) c4691tlrl c4691tlrr (by decide +kernel) c4691tlrl_closed c4691tlrr_closed
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4058454667200) c4691tll c4691tlr (by decide +kernel) c4691tll_closed c4691tlr_closed
theorem c4691trll_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trll.values = true := by
  decide +kernel
theorem c4691trlr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trlr.values = true := by
  decide +kernel
theorem c4691trl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2325740912346) c4691trll c4691trlr (by decide +kernel) c4691trll_closed c4691trlr_closed
theorem c4691trrl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trrl.values = true := by
  decide +kernel
theorem c4691trrr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trrr.values = true := by
  decide +kernel
theorem c4691trr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3371563835) c4691trrl c4691trrr (by decide +kernel) c4691trrl_closed c4691trrr_closed
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72611825711) c4691trl c4691trr (by decide +kernel) c4691trl_closed c4691trr_closed
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741742800245) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 4545815497
noncomputable def c4692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0f03cfc0f0033c3ccc3f330000c33030fc0c3303c
noncomputable def c4692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c7c0cd3c33430fccccf0f33cfccf03cfc
noncomputable def c4692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c4692tll c4692tlr
noncomputable def c4692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033f33c803f23c0cfc032cf334fccdff337c0f2
noncomputable def c4692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3f3cffcf33c03c3cf3cc3ccf0f3fc3cf3cf3
noncomputable def c4692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4692trl c4692trr
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c4692t⟩
theorem c4692tll_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tll.values = true := by
  decide +kernel
theorem c4692tlr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tlr.values = true := by
  decide +kernel
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c4692tll c4692tlr (by decide +kernel) c4692tll_closed c4692tlr_closed
theorem c4692trl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trl.values = true := by
  decide +kernel
theorem c4692trr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trr.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4692trl c4692trr (by decide +kernel) c4692trl_closed c4692trr_closed
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 4737815497
noncomputable def c4693tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c00cf3c33c0ccf3f330000c330303ccc3303c
noncomputable def c4693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3343ccdcf33400f1fccf030fc0f3f3c0cd
noncomputable def c4693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4693tll c4693tlr
noncomputable def c4693trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fc0cc30f3cc3cc03f2f00cbc0f2f33c8f033
noncomputable def c4693trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3ffcf30f3cf3cf33f3ccf00f
noncomputable def c4693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c4693trl c4693trr
noncomputable def c4693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c4693tl c4693tr
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c4693t⟩
theorem c4693tll_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693tll.values = true := by
  decide +kernel
theorem c4693tlr_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693tlr.values = true := by
  decide +kernel
theorem c4693tl_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4693tll c4693tlr (by decide +kernel) c4693tll_closed c4693tlr_closed
theorem c4693trl_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693trl.values = true := by
  decide +kernel
theorem c4693trr_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693trr.values = true := by
  decide +kernel
theorem c4693tr_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c4693trl c4693trr (by decide +kernel) c4693trl_closed c4693trr_closed
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 2) c4693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c4693tl c4693tr (by decide +kernel) c4693tl_closed c4693tr_closed
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 4929815497
noncomputable def c4694tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x63eeb9c000e000e250003d5c38940000efbae700007eae180000000006022c38000180df0e00006036c9800058c
noncomputable def c4694tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ed8efbaf327b6012ebcc3c58efbaf300788078fb064f69abbec0078feaefb064f7fabbec0f16012ebcc
noncomputable def c4694tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32387035056) c4694tlll c4694tllr
noncomputable def c4694tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818b263c7f7536c98f1fdd464f601e3fc22c9d5dfdd49ed98fbaf322c98009dd4db2600277536c9d5dfdd4
noncomputable def c4694tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ed804d5d740038f1f7453c5804d5d776c9800972d3c58000f0767be0003c1d8b260025cb4003d5df745
noncomputable def c4694tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89928321) c4694tlrl c4694tlrr
noncomputable def c4694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036802517964) c4694tll c4694tlr
noncomputable def c4694trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c98f1f76d8b27577ddb76c9d5df76d8b263c7ddb4f1663f575d3c58efd5d767b63bf575d00018fd5d767b663f575d
noncomputable def c4694trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c598fd66e8f163bf59ba9ed8efd66e8f1601359ba9ef80000e0800000653820000e194e0a7b601359ba
noncomputable def c4694trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036697731970) c4694trll c4694trlr
noncomputable def c4694trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb2e0026aed93d8000e278b2e0026aec078a6ae60f9ed8000e789935800048301e2000183c078feae60f
noncomputable def c4694trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64f601e19fd93da6ae67f64f7fab99fe2cb8f1fabb8b2f577eaef6cbd5dfabb002e3c7eaef6cb8f1fabb
noncomputable def c4694trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3177052859) c4694trrl c4694trrr
noncomputable def c4694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729019660730) c4694trl c4694trr
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62871389) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e3f577c03c63f577ea04d7f5726ae0013570c0018000), (unpackWindows 9 3 5 0x4f7c64f7b64e2c980f19ed878b00038000), c4694t⟩
theorem c4694tlll_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tlll.values = true := by
  decide +kernel
theorem c4694tllr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tllr.values = true := by
  decide +kernel
theorem c4694tll_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32387035056) c4694tlll c4694tllr (by decide +kernel) c4694tlll_closed c4694tllr_closed
theorem c4694tlrl_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tlrl.values = true := by
  decide +kernel
theorem c4694tlrr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tlrr.values = true := by
  decide +kernel
theorem c4694tlr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89928321) c4694tlrl c4694tlrr (by decide +kernel) c4694tlrl_closed c4694tlrr_closed
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036802517964) c4694tll c4694tlr (by decide +kernel) c4694tll_closed c4694tlr_closed
theorem c4694trll_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trll.values = true := by
  decide +kernel
theorem c4694trlr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trlr.values = true := by
  decide +kernel
theorem c4694trl_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036697731970) c4694trll c4694trlr (by decide +kernel) c4694trll_closed c4694trlr_closed
theorem c4694trrl_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trrl.values = true := by
  decide +kernel
theorem c4694trrr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trrr.values = true := by
  decide +kernel
theorem c4694trr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3177052859) c4694trrl c4694trrr (by decide +kernel) c4694trrl_closed c4694trrr_closed
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729019660730) c4694trl c4694trr (by decide +kernel) c4694trl_closed c4694trr_closed
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 2) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62871389) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 3851431497
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf37c0320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0e3c03fcf0ec3c38cf0e0fc38c3f2f0fc803f2cccc8f332c0fc80f0e
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 3864231497
noncomputable def c4696tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed4000381d0000f82a074003a9ef7c0000ef7bdf0000000032813b66000df00003be0a7c000000000601a838000180000e000da50003c14f7c0
noncomputable def c4696tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38df053601da000103c00029f03820000f7c0e0807680709a23b500000e0800000653820000a7be0740003def81d01da01be1340004150382
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68483101) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1be0f7bd4f7c14f00def8280018000), (unpackWindows 4 3 5 0x1da76a00038000), c4696t⟩
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tl.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tr.values = true := by
  decide +kernel
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68483101) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 3867431497
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3def81d000157be0740000003281000f0555f00003be0aac83b50000e074003bdef7c0000f57bdf00003800369400000000601a8380001803b6e000df00003aaaf7c0
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe37c14d8076800040f00010548e080003e0a91e01da01c2e880003df0382000157c0e08ed4000038200010556074076806f85d00000194e080002ab0382
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44759069) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41551be0aabeaf7bdef00def8280018000), (unpackWindows 4 3 5 0x1da76a00038000), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 2) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 2) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 2) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44759069) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 3870631497
noncomputable def c4698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033430fc003c433f0000c33030fc3c03ff0
noncomputable def c4698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f0e3c03c0f3203f37c0323ccc803f2
noncomputable def c4698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4698tl c4698tr
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c4698t⟩
theorem c4698tl_closed : every (GhostNGram.checkLocal c4698M c4698S 2) c4698tl.values = true := by
  decide +kernel
theorem c4698tr_closed : every (GhostNGram.checkLocal c4698M c4698S 2) c4698tr.values = true := by
  decide +kernel
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 2) c4698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4698tl c4698tr (by decide +kernel) c4698tl_closed c4698tr_closed
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 3877031497
noncomputable def c4699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334fff00c3f000f10cfc0f3f0000c33030fc3c03ff0
noncomputable def c4699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f00fc80f3e0fcf8f33203f343fcdf00c80f32
noncomputable def c4699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4699tl c4699tr
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c4699t⟩
theorem c4699tl_closed : every (GhostNGram.checkLocal c4699M c4699S 2) c4699tl.values = true := by
  decide +kernel
theorem c4699tr_closed : every (GhostNGram.checkLocal c4699M c4699S 2) c4699tr.values = true := by
  decide +kernel
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 2) c4699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4699tl c4699tr (by decide +kernel) c4699tl_closed c4699tr_closed
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 3880231497
noncomputable def c4700tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c40f1f3f0ffcfff0ff0ffc0cf000c0c30f3c0cfc
noncomputable def c4700tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f34c0d0334ff133c7cf1ffc70cd
noncomputable def c4700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4700tll c4700tlr
noncomputable def c4700trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f833e3fcbff200fbf320fcb332c0c83323ccb3f2
noncomputable def c4700trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cffefffbc0fc3f83fe3cfbf3e03fb3fe
noncomputable def c4700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4700trl c4700trr
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4700t⟩
theorem c4700tll_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tll.values = true := by
  decide +kernel
theorem c4700tlr_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tlr.values = true := by
  decide +kernel
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4700tll c4700tlr (by decide +kernel) c4700tll_closed c4700tlr_closed
theorem c4700trl_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700trl.values = true := by
  decide +kernel
theorem c4700trr_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700trr.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4700trl c4700trr (by decide +kernel) c4700trl_closed c4700trr_closed
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 1) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 3883431497
noncomputable def c4701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cbc0cd3cf37f3cd0c3f3f0fc000c33030fc3c000f1
noncomputable def c4701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3fcfbff3e3c03ff3f2fccc803f23cfc83f3e
noncomputable def c4701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c4701tl c4701tr
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4701t⟩
theorem c4701tl_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tl.values = true := by
  decide +kernel
theorem c4701tr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tr.values = true := by
  decide +kernel
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c4701tl c4701tr (by decide +kernel) c4701tl_closed c4701tr_closed
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 3893031497
noncomputable def c4702tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f3c33cf03f3c3f0f0000c330303c3c00cf0
noncomputable def c4702tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f030fccc3f0fff03cfc3f3f00ffc3fff0
noncomputable def c4702tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c4702tlll c4702tllr
noncomputable def c4702tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ffccfff033fcf33f03cfccf3f333fc
noncomputable def c4702tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3433cdccf34c3cd30337c0cd00f37c3cd
noncomputable def c4702tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c4702tlrl c4702tlrr
noncomputable def c4702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c4702tll c4702tlr
noncomputable def c4702trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccb33323cccbc0320ff373fcd3ff343332
noncomputable def c4702trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc80ff233fc8c3f2cfcc8ff3200fcbc3f2
noncomputable def c4702trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c4702trll c4702trlr
noncomputable def c4702trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffbc0fef33f83f3e03cf8cf3ef3cfb3f3e
noncomputable def c4702trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cff0f3c03c3f0fcfc3cf0cf
noncomputable def c4702trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c4702trrl c4702trrr
noncomputable def c4702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c4702trl c4702trr
noncomputable def c4702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4702tl c4702tr
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30fc300), c4702t⟩
theorem c4702tlll_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tlll.values = true := by
  decide +kernel
theorem c4702tllr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tllr.values = true := by
  decide +kernel
theorem c4702tll_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c4702tlll c4702tllr (by decide +kernel) c4702tlll_closed c4702tllr_closed
theorem c4702tlrl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tlrl.values = true := by
  decide +kernel
theorem c4702tlrr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tlrr.values = true := by
  decide +kernel
theorem c4702tlr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c4702tlrl c4702tlrr (by decide +kernel) c4702tlrl_closed c4702tlrr_closed
theorem c4702tl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c4702tll c4702tlr (by decide +kernel) c4702tll_closed c4702tlr_closed
theorem c4702trll_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trll.values = true := by
  decide +kernel
theorem c4702trlr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trlr.values = true := by
  decide +kernel
theorem c4702trl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c4702trll c4702trlr (by decide +kernel) c4702trll_closed c4702trlr_closed
theorem c4702trrl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trrl.values = true := by
  decide +kernel
theorem c4702trrr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trrr.values = true := by
  decide +kernel
theorem c4702trr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c4702trrl c4702trrr (by decide +kernel) c4702trrl_closed c4702trrr_closed
theorem c4702tr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c4702trl c4702trr (by decide +kernel) c4702trl_closed c4702trr_closed
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4702tl c4702tr (by decide +kernel) c4702tl_closed c4702tr_closed
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 3896231497
noncomputable def c4703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fc0f3f3fff0fcfc03ff00c3f03cf0ff3c030f0000c33030fc3c033f0
noncomputable def c4703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cd03f37cccdf03340ccd00f34fcf13cfc400f1ccff33ffc3c3c4fff1
noncomputable def c4703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c4703tll c4703tlr
noncomputable def c4703trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ecfcfbc03ef0fcbcff2f3cf80f323fcc803323ff37c0323ccc803f2
noncomputable def c4703trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3c03cff0f3f33fcffe0fff833fef33fbc3feccffb3ffe
noncomputable def c4703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c4703trl c4703trr
noncomputable def c4703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c4703tl c4703tr
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c4703t⟩
theorem c4703tll_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703tll.values = true := by
  decide +kernel
theorem c4703tlr_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703tlr.values = true := by
  decide +kernel
theorem c4703tl_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c4703tll c4703tlr (by decide +kernel) c4703tll_closed c4703tlr_closed
theorem c4703trl_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703trl.values = true := by
  decide +kernel
theorem c4703trr_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703trr.values = true := by
  decide +kernel
theorem c4703tr_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c4703trl c4703trr (by decide +kernel) c4703trl_closed c4703trr_closed
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 2) c4703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c4703tl c4703tr (by decide +kernel) c4703tl_closed c4703tr_closed
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 3899431497
noncomputable def c4704tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf1a3737269e80038d03bfa000e3400038003794000000006012a380001807a8e00006033a980034c4
noncomputable def c4704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bd40000e080778071a759a540000e08ef50003a1dee7b1a3737000000032819a54000e8775348071a75
noncomputable def c4704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1073413151964) c4704tll c4704tlr
noncomputable def c4704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcf7238d34dc077800050f01f238d34df3dcd1b7eeaee7401c674807cd1b7eead4d2000143fb9d468dbce000e38d1af8f9d468dbced4d201d3aa800051b738200011a36e7b3a98e346a601de01d3aa8f9d00719d2
noncomputable def c4704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4704tl c4704tr
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3400e31a340018000), (unpackWindows 13 3 5 0x773d3e7bdce8f9d67b901f39d4c0779dea9a55a9a40038000), c4704t⟩
theorem c4704tll_closed : every (GhostNGram.checkLocal c4704M c4704S 2) c4704tll.values = true := by
  decide +kernel
theorem c4704tlr_closed : every (GhostNGram.checkLocal c4704M c4704S 2) c4704tlr.values = true := by
  decide +kernel
theorem c4704tl_closed : every (GhostNGram.checkLocal c4704M c4704S 2) c4704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1073413151964) c4704tll c4704tlr (by decide +kernel) c4704tll_closed c4704tlr_closed
theorem c4704tr_closed : every (GhostNGram.checkLocal c4704M c4704S 2) c4704tr.values = true := by
  decide +kernel
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 2) c4704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4704tl c4704tr (by decide +kernel) c4704tl_closed c4704tr_closed
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 3969839497
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40cdc337cfc00c0c3033f00f1
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cf03fc0c303cfc8ff2ffcb303
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 1) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 4033839497
noncomputable def c4706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0f103370cd33f3cfc00c0c3030f00f1
noncomputable def c4706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3033c0ff03ffcbc030fcb3f23fc8303
noncomputable def c4706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4706tl c4706tr
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4706t⟩
theorem c4706tl_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706tl.values = true := by
  decide +kernel
theorem c4706tr_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706tr.values = true := by
  decide +kernel
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4706tl c4706tr (by decide +kernel) c4706tl_closed c4706tr_closed
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 4097839497
noncomputable def c4707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc80cdc334032f3f00f100c0c3033f30f1
noncomputable def c4707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0c3c30c00fcc0cf033fcbff20c0ff03
noncomputable def c4707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4707tl c4707tr
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4707t⟩
theorem c4707tl_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707tl.values = true := by
  decide +kernel
theorem c4707tr_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707tr.values = true := by
  decide +kernel
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4707tl c4707tr (by decide +kernel) c4707tl_closed c4707tr_closed
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 4225839497
noncomputable def c4708t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03fc03200fc8f3030c3f000f1000c330300f0f3c0cd
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c4708t⟩
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 2) c4708t.values = true := by
  decide +kernel
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
noncomputable def c4709M : Machine 4 := unpackMachine4 4289839497
noncomputable def c4709tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38e18535000e38594d4003d61653500015860a04127c2b0ae00000000ca04ed4000381d049f0ac2b60003d618694049e01c2b60003800369400000000601a838000180000e3861a501278070ae0
noncomputable def c4709tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76c2b0b6300010ac312c0768070b6300010c2a47c076800040f00010b2a47c0768070c2300243861ea80090e167aa00255859ea80000065382002558560f4ed4000038200010c14e0800956187aa
noncomputable def c4709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430687293) c4709tl c4709tr
noncomputable def c4709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0c0e18ac2c385ab0a8e15856001c00018000), (unpackWindows 5 3 5 0x1201da76a00038000), c4709t⟩
theorem c4709tl_closed : every (GhostNGram.checkLocal c4709M c4709S 2) c4709tl.values = true := by
  decide +kernel
theorem c4709tr_closed : every (GhostNGram.checkLocal c4709M c4709S 2) c4709tr.values = true := by
  decide +kernel
theorem c4709t_closed : every (GhostNGram.checkLocal c4709M c4709S 2) c4709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430687293) c4709tl c4709tr (by decide +kernel) c4709tl_closed c4709tr_closed
noncomputable def c4709 : VerifiedNonhalting4 := ⟨c4709M,
  GhostNGram.check_neverHalts c4709M c4709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4709t_closed)⟩
noncomputable def c4710M : Machine 4 := unpackMachine4 4417839497
noncomputable def c4710tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa463195d3bd40000e08076007195d0000000ca04ef5000391d002838c657414b80718c8052e38c6320003800379400000000601ea380001803b2e000e32014bc6318c8
noncomputable def c4710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e5863f000118cb14c0778072c2b01de000143c0004658a1f000e38cb0cc000610840300012c2100c00a4632be201d801caf8800a0e32be20000842100c0004658403
noncomputable def c4710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4710tl c4710tr
noncomputable def c4710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8cb118c871900728c6238c4038cb08c21084200018000), (unpackWindows 6 3 5 0xa00ef01d877a80038000), c4710t⟩
theorem c4710tl_closed : every (GhostNGram.checkLocal c4710M c4710S 2) c4710tl.values = true := by
  decide +kernel
theorem c4710tr_closed : every (GhostNGram.checkLocal c4710M c4710S 2) c4710tr.values = true := by
  decide +kernel
theorem c4710t_closed : every (GhostNGram.checkLocal c4710M c4710S 2) c4710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4710tl c4710tr (by decide +kernel) c4710tl_closed c4710tr_closed
noncomputable def c4710 : VerifiedNonhalting4 := ⟨c4710M,
  GhostNGram.check_neverHalts c4710M c4710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4710t_closed)⟩
noncomputable def c4711M : Machine 4 := unpackMachine4 4545839497
noncomputable def c4711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf37c0320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c4711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fcfc3ccf0f03c3f0f0ff3c3f33333cccfc3f2c0fc8c3f20ccccf00f
noncomputable def c4711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4711tl c4711tr
noncomputable def c4711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c4711t⟩
theorem c4711tl_closed : every (GhostNGram.checkLocal c4711M c4711S 2) c4711tl.values = true := by
  decide +kernel
theorem c4711tr_closed : every (GhostNGram.checkLocal c4711M c4711S 2) c4711tr.values = true := by
  decide +kernel
theorem c4711t_closed : every (GhostNGram.checkLocal c4711M c4711S 2) c4711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4711tl c4711tr (by decide +kernel) c4711tl_closed c4711tr_closed
noncomputable def c4711 : VerifiedNonhalting4 := ⟨c4711M,
  GhostNGram.check_neverHalts c4711M c4711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4711t_closed)⟩
noncomputable def c4712M : Machine 4 := unpackMachine4 4673839497
noncomputable def c4712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb032f0c8ccd03370cdf3340f133f3cfc30f003030c3c30f0f30f1
noncomputable def c4712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc0f3ccff330c3c333ffcbc33cfc8cf2f3c83f23fcb333
noncomputable def c4712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4712tl c4712tr
noncomputable def c4712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4712t⟩
theorem c4712tl_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tl.values = true := by
  decide +kernel
theorem c4712tr_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712tr.values = true := by
  decide +kernel
theorem c4712t_closed : every (GhostNGram.checkLocal c4712M c4712S 1) c4712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4712tl c4712tr (by decide +kernel) c4712tl_closed c4712tr_closed
noncomputable def c4712 : VerifiedNonhalting4 := ⟨c4712M,
  GhostNGram.check_neverHalts c4712M c4712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4712t_closed)⟩
noncomputable def c4713M : Machine 4 := unpackMachine4 4737839497
noncomputable def c4713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80cdc337032f3f00f100c0c3033f30f1
noncomputable def c4713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf3333fcbff20cccf33
noncomputable def c4713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4713tl c4713tr
noncomputable def c4713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4713t⟩
theorem c4713tl_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tl.values = true := by
  decide +kernel
theorem c4713tr_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713tr.values = true := by
  decide +kernel
theorem c4713t_closed : every (GhostNGram.checkLocal c4713M c4713S 1) c4713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4713tl c4713tr (by decide +kernel) c4713tl_closed c4713tr_closed
noncomputable def c4713 : VerifiedNonhalting4 := ⟨c4713M,
  GhostNGram.check_neverHalts c4713M c4713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4713t_closed)⟩
noncomputable def c4714M : Machine 4 := unpackMachine4 4865839497
noncomputable def c4714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3cf3333c03c03f2f00cbc0f23c0cc00f10f3f33cfc0c3f00030cc0c3303ccc3f3c0cd
noncomputable def c4714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c4714t⟩
theorem c4714t_closed : every (GhostNGram.checkLocal c4714M c4714S 2) c4714t.values = true := by
  decide +kernel
noncomputable def c4714 : VerifiedNonhalting4 := ⟨c4714M,
  GhostNGram.check_neverHalts c4714M c4714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4714t_closed)⟩
noncomputable def c4715M : Machine 4 := unpackMachine4 4929839497
noncomputable def c4715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3f030fccc3f03cfccc0f0333c000c330300c0f3333c
noncomputable def c4715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032cf33433cdccf3730cdc03c7c0cd0c3343ccd
noncomputable def c4715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4715tll c4715tlr
noncomputable def c4715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccf03f2f0fc8f033c33cbccf2c03cbc0f2033c803f2
noncomputable def c4715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f3cc3c0f0fc3c3f030f3f3ccf00f00c3fc30f
noncomputable def c4715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c4715trl c4715trr
noncomputable def c4715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c4715tl c4715tr
noncomputable def c4715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c4715t⟩
theorem c4715tll_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715tll.values = true := by
  decide +kernel
theorem c4715tlr_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715tlr.values = true := by
  decide +kernel
theorem c4715tl_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4715tll c4715tlr (by decide +kernel) c4715tll_closed c4715tlr_closed
theorem c4715trl_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715trl.values = true := by
  decide +kernel
theorem c4715trr_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715trr.values = true := by
  decide +kernel
theorem c4715tr_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c4715trl c4715trr (by decide +kernel) c4715trl_closed c4715trr_closed
theorem c4715t_closed : every (GhostNGram.checkLocal c4715M c4715S 2) c4715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c4715tl c4715tr (by decide +kernel) c4715tl_closed c4715tr_closed
noncomputable def c4715 : VerifiedNonhalting4 := ⟨c4715M,
  GhostNGram.check_neverHalts c4715M c4715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4715t_closed)⟩
noncomputable def c4716M : Machine 4 := unpackMachine4 3969855497
noncomputable def c4716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703103c70f1f0f0cfc00c0c3030f3cfc
noncomputable def c4716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c8cf2f3cb3f2
noncomputable def c4716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4716tl c4716tr
noncomputable def c4716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4716t⟩
theorem c4716tl_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716tl.values = true := by
  decide +kernel
theorem c4716tr_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716tr.values = true := by
  decide +kernel
theorem c4716t_closed : every (GhostNGram.checkLocal c4716M c4716S 1) c4716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4716tl c4716tr (by decide +kernel) c4716tl_closed c4716tr_closed
noncomputable def c4716 : VerifiedNonhalting4 := ⟨c4716M,
  GhostNGram.check_neverHalts c4716M c4716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4716t_closed)⟩
noncomputable def c4717M : Machine 4 := unpackMachine4 4033855497
noncomputable def c4717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2f00f3f2c0c83f23fc80fd03c70f133f003030c0c3cf3f30fd
noncomputable def c4717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4717t⟩
theorem c4717t_closed : every (GhostNGram.checkLocal c4717M c4717S 1) c4717t.values = true := by
  decide +kernel
noncomputable def c4717 : VerifiedNonhalting4 := ⟨c4717M,
  GhostNGram.check_neverHalts c4717M c4717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4717t_closed)⟩
noncomputable def c4718M : Machine 4 := unpackMachine4 4097855497
noncomputable def c4718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4cfc00c0c3030f3cfc
noncomputable def c4718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00fff20fcb3f23fc8003
noncomputable def c4718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4718tl c4718tr
noncomputable def c4718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4718t⟩
theorem c4718tl_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tl.values = true := by
  decide +kernel
theorem c4718tr_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718tr.values = true := by
  decide +kernel
theorem c4718t_closed : every (GhostNGram.checkLocal c4718M c4718S 1) c4718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4718tl c4718tr (by decide +kernel) c4718tl_closed c4718tr_closed
noncomputable def c4718 : VerifiedNonhalting4 := ⟨c4718M,
  GhostNGram.check_neverHalts c4718M c4718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4718t_closed)⟩
noncomputable def c4719M : Machine 4 := unpackMachine4 4225855497
noncomputable def c4719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cfc03c7c3c00c0c3030f0cfc
noncomputable def c4719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2f00f3f2c3f70320fc8ff2
noncomputable def c4719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4719tl c4719tr
noncomputable def c4719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4719t⟩
theorem c4719tl_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tl.values = true := by
  decide +kernel
theorem c4719tr_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719tr.values = true := by
  decide +kernel
theorem c4719t_closed : every (GhostNGram.checkLocal c4719M c4719S 1) c4719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4719tl c4719tr (by decide +kernel) c4719tl_closed c4719tr_closed
noncomputable def c4719 : VerifiedNonhalting4 := ⟨c4719M,
  GhostNGram.check_neverHalts c4719M c4719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4719t_closed)⟩
noncomputable def c4720M : Machine 4 := unpackMachine4 4289855497
noncomputable def c4720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c4720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c0c83f2c3f4cfdf3f73f2
noncomputable def c4720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4720tl c4720tr
noncomputable def c4720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4720t⟩
theorem c4720tl_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tl.values = true := by
  decide +kernel
theorem c4720tr_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720tr.values = true := by
  decide +kernel
theorem c4720t_closed : every (GhostNGram.checkLocal c4720M c4720S 1) c4720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4720tl c4720tr (by decide +kernel) c4720tl_closed c4720tr_closed
noncomputable def c4720 : VerifiedNonhalting4 := ⟨c4720M,
  GhostNGram.check_neverHalts c4720M c4720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4720t_closed)⟩
noncomputable def c4721M : Machine 4 := unpackMachine4 4417855497
noncomputable def c4721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4cfc00c0c3030f3cfc
noncomputable def c4721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303cff2c0c83f2cfcbff2
noncomputable def c4721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4721tl c4721tr
noncomputable def c4721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4721t⟩
theorem c4721tl_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721tl.values = true := by
  decide +kernel
theorem c4721tr_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721tr.values = true := by
  decide +kernel
theorem c4721t_closed : every (GhostNGram.checkLocal c4721M c4721S 1) c4721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4721tl c4721tr (by decide +kernel) c4721tl_closed c4721tr_closed
noncomputable def c4721 : VerifiedNonhalting4 := ⟨c4721M,
  GhostNGram.check_neverHalts c4721M c4721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4721t_closed)⟩
noncomputable def c4722M : Machine 4 := unpackMachine4 4545855497
noncomputable def c4722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c4722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f233f7cfdc0cb3f2
noncomputable def c4722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4722tl c4722tr
noncomputable def c4722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4722t⟩
theorem c4722tl_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tl.values = true := by
  decide +kernel
theorem c4722tr_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722tr.values = true := by
  decide +kernel
theorem c4722t_closed : every (GhostNGram.checkLocal c4722M c4722S 1) c4722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4722tl c4722tr (by decide +kernel) c4722tl_closed c4722tr_closed
noncomputable def c4722 : VerifiedNonhalting4 := ⟨c4722M,
  GhostNGram.check_neverHalts c4722M c4722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4722t_closed)⟩
noncomputable def c4723M : Machine 4 := unpackMachine4 4673855497
noncomputable def c4723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c4723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc33f0c83f233f7cfdc0cb3f2
noncomputable def c4723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4723tl c4723tr
noncomputable def c4723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4723t⟩
theorem c4723tl_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tl.values = true := by
  decide +kernel
theorem c4723tr_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723tr.values = true := by
  decide +kernel
theorem c4723t_closed : every (GhostNGram.checkLocal c4723M c4723S 1) c4723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4723tl c4723tr (by decide +kernel) c4723tl_closed c4723tr_closed
noncomputable def c4723 : VerifiedNonhalting4 := ⟨c4723M,
  GhostNGram.check_neverHalts c4723M c4723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4723t_closed)⟩
noncomputable def c4724M : Machine 4 := unpackMachine4 4737855497
noncomputable def c4724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2f0cf3f2c0c83f23fc80fd03c70f133f003030c0c3cf3f30fd
noncomputable def c4724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4724t⟩
theorem c4724t_closed : every (GhostNGram.checkLocal c4724M c4724S 1) c4724t.values = true := by
  decide +kernel
noncomputable def c4724 : VerifiedNonhalting4 := ⟨c4724M,
  GhostNGram.check_neverHalts c4724M c4724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4724t_closed)⟩
noncomputable def c4725M : Machine 4 := unpackMachine4 4865855497
noncomputable def c4725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2f0cf3f2c0c83f23fc80fd03c70f133f003030c0c3cf3f30fd
noncomputable def c4725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4725t⟩
theorem c4725t_closed : every (GhostNGram.checkLocal c4725M c4725S 1) c4725t.values = true := by
  decide +kernel
noncomputable def c4725 : VerifiedNonhalting4 := ⟨c4725M,
  GhostNGram.check_neverHalts c4725M c4725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4725t_closed)⟩
noncomputable def c4726M : Machine 4 := unpackMachine4 4929855497
noncomputable def c4726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c7c3c00c0c3030f0cfc
noncomputable def c4726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f233f7cfdc0cb3f2
noncomputable def c4726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4726tl c4726tr
noncomputable def c4726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4726t⟩
theorem c4726tl_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tl.values = true := by
  decide +kernel
theorem c4726tr_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726tr.values = true := by
  decide +kernel
theorem c4726t_closed : every (GhostNGram.checkLocal c4726M c4726S 1) c4726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4726tl c4726tr (by decide +kernel) c4726tl_closed c4726tr_closed
noncomputable def c4726 : VerifiedNonhalting4 := ⟨c4726M,
  GhostNGram.check_neverHalts c4726M c4726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4726t_closed)⟩
noncomputable def c4727M : Machine 4 := unpackMachine4 3848263497
noncomputable def c4727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f40f1c3c403df3f0c3100c0c3033f3c31
noncomputable def c4727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef03c0cec338ccecfc8ff2c3f70320fcbff2
noncomputable def c4727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4727tl c4727tr
noncomputable def c4727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4727t⟩
theorem c4727tl_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tl.values = true := by
  decide +kernel
theorem c4727tr_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727tr.values = true := by
  decide +kernel
theorem c4727t_closed : every (GhostNGram.checkLocal c4727M c4727S 1) c4727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4727tl c4727tr (by decide +kernel) c4727tl_closed c4727tr_closed
noncomputable def c4727 : VerifiedNonhalting4 := ⟨c4727M,
  GhostNGram.check_neverHalts c4727M c4727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4727t_closed)⟩
noncomputable def c4728M : Machine 4 := unpackMachine4 3851463497
noncomputable def c4728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fdf3f3c3100c0c3033f00f1
noncomputable def c4728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc038ccef338ff2c0c83f2cfcbff2
noncomputable def c4728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4728tl c4728tr
noncomputable def c4728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4728t⟩
theorem c4728tl_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tl.values = true := by
  decide +kernel
theorem c4728tr_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728tr.values = true := by
  decide +kernel
theorem c4728t_closed : every (GhostNGram.checkLocal c4728M c4728S 1) c4728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4728tl c4728tr (by decide +kernel) c4728tl_closed c4728tr_closed
noncomputable def c4728 : VerifiedNonhalting4 := ⟨c4728M,
  GhostNGram.check_neverHalts c4728M c4728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4728t_closed)⟩
noncomputable def c4729M : Machine 4 := unpackMachine4 3854663497
noncomputable def c4729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fdf3f3c3100c0c3033f00f1
noncomputable def c4729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccec03cff2c0c83f2cfcbff2
noncomputable def c4729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4729tl c4729tr
noncomputable def c4729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4729t⟩
theorem c4729tl_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tl.values = true := by
  decide +kernel
theorem c4729tr_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729tr.values = true := by
  decide +kernel
theorem c4729t_closed : every (GhostNGram.checkLocal c4729M c4729S 1) c4729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4729tl c4729tr (by decide +kernel) c4729tl_closed c4729tr_closed
noncomputable def c4729 : VerifiedNonhalting4 := ⟨c4729M,
  GhostNGram.check_neverHalts c4729M c4729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4729t_closed)⟩
noncomputable def c4730M : Machine 4 := unpackMachine4 3867463497
noncomputable def c4730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32817aa60001234003e730bc0000f0832f4153480002813bf602c2f000039730bc000000000601ea38000180000e000de50003c330bc0
noncomputable def c4730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2708313741349739cc104d30ce7304134e739cc17cd2001730413480b9cc10001065e674000661799d04d398432c4134c219cc1
noncomputable def c4730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839375773) c4730tll c4730tlr
noncomputable def c4730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ea980058263be602e6098000661038200010650e08000420ca1e01de585e7b4ef5000038200265cc1374009c3304dd00279cc13740000065382
noncomputable def c4730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de000143c077973084e00010cc2138000673084e01de58436a8003e61063e00265ce6098009c33982600279ce6098ef500b084e
noncomputable def c4730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2619447334) c4730trl c4730trr
noncomputable def c4730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029048042717) c4730tl c4730tr
noncomputable def c4730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339cc3392e73086405ce73086605cc330800b0841800140018000), (unpackWindows 7 3 5 0x77cdea9801301de77a80038000), c4730t⟩
theorem c4730tll_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730tll.values = true := by
  decide +kernel
theorem c4730tlr_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730tlr.values = true := by
  decide +kernel
theorem c4730tl_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839375773) c4730tll c4730tlr (by decide +kernel) c4730tll_closed c4730tlr_closed
theorem c4730trl_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730trl.values = true := by
  decide +kernel
theorem c4730trr_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730trr.values = true := by
  decide +kernel
theorem c4730tr_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2619447334) c4730trl c4730trr (by decide +kernel) c4730trl_closed c4730trr_closed
theorem c4730t_closed : every (GhostNGram.checkLocal c4730M c4730S 2) c4730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029048042717) c4730tl c4730tr (by decide +kernel) c4730tl_closed c4730tr_closed
noncomputable def c4730 : VerifiedNonhalting4 := ⟨c4730M,
  GhostNGram.check_neverHalts c4730M c4730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4730t_closed)⟩
noncomputable def c4731M : Machine 4 := unpackMachine4 3880263497
noncomputable def c4731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7cfc00c0c3033f3c31
noncomputable def c4731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8cfef3fb3f2c3f70320fc8ff2
noncomputable def c4731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4731tl c4731tr
noncomputable def c4731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4731t⟩
theorem c4731tl_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731tl.values = true := by
  decide +kernel
theorem c4731tr_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731tr.values = true := by
  decide +kernel
theorem c4731t_closed : every (GhostNGram.checkLocal c4731M c4731S 1) c4731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4731tl c4731tr (by decide +kernel) c4731tl_closed c4731tr_closed
noncomputable def c4731 : VerifiedNonhalting4 := ⟨c4731M,
  GhostNGram.check_neverHalts c4731M c4731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4731t_closed)⟩
noncomputable def c4732M : Machine 4 := unpackMachine4 3883463497
noncomputable def c4732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7c3000c0c3033f00f1
noncomputable def c4732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03fff2f0f8cfe0fcb3f2f3f7032f0c8ff2
noncomputable def c4732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4732tl c4732tr
noncomputable def c4732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4732t⟩
theorem c4732tl_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732tl.values = true := by
  decide +kernel
theorem c4732tr_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732tr.values = true := by
  decide +kernel
theorem c4732t_closed : every (GhostNGram.checkLocal c4732M c4732S 1) c4732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4732tl c4732tr (by decide +kernel) c4732tl_closed c4732tr_closed
noncomputable def c4732 : VerifiedNonhalting4 := ⟨c4732M,
  GhostNGram.check_neverHalts c4732M c4732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4732t_closed)⟩
noncomputable def c4733M : Machine 4 := unpackMachine4 3886663497
noncomputable def c4733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7cfc00c0c3033f3c31
noncomputable def c4733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2c0c83f2cfcbff2
noncomputable def c4733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4733tl c4733tr
noncomputable def c4733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4733t⟩
theorem c4733tl_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tl.values = true := by
  decide +kernel
theorem c4733tr_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733tr.values = true := by
  decide +kernel
theorem c4733t_closed : every (GhostNGram.checkLocal c4733M c4733S 1) c4733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4733tl c4733tr (by decide +kernel) c4733tl_closed c4733tr_closed
noncomputable def c4733 : VerifiedNonhalting4 := ⟨c4733M,
  GhostNGram.check_neverHalts c4733M c4733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4733t_closed)⟩
noncomputable def c4734M : Machine 4 := unpackMachine4 3893063497
noncomputable def c4734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3cfc0ff3cf000c0c3033c0cfc
noncomputable def c4734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f70f1fff3c3103c4c3d
noncomputable def c4734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4734tll c4734tlr
noncomputable def c4734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333ccfeffcb03ef3fb3f2c0c83f23ff7cfd0ff73fdfff4ff2
noncomputable def c4734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4734tl c4734tr
noncomputable def c4734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4734t⟩
theorem c4734tll_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tll.values = true := by
  decide +kernel
theorem c4734tlr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tlr.values = true := by
  decide +kernel
theorem c4734tl_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4734tll c4734tlr (by decide +kernel) c4734tll_closed c4734tlr_closed
theorem c4734tr_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734tr.values = true := by
  decide +kernel
theorem c4734t_closed : every (GhostNGram.checkLocal c4734M c4734S 1) c4734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4734tl c4734tr (by decide +kernel) c4734tl_closed c4734tr_closed
noncomputable def c4734 : VerifiedNonhalting4 := ⟨c4734M,
  GhostNGram.check_neverHalts c4734M c4734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4734t_closed)⟩
noncomputable def c4735M : Machine 4 := unpackMachine4 3896263497
noncomputable def c4735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c4cfc00c0c30f3f30f1
noncomputable def c4735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f3fcbff233fb0320fc8ffd0ff73fdfff73f2
noncomputable def c4735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4735tl c4735tr
noncomputable def c4735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4735t⟩
theorem c4735tl_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tl.values = true := by
  decide +kernel
theorem c4735tr_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735tr.values = true := by
  decide +kernel
theorem c4735t_closed : every (GhostNGram.checkLocal c4735M c4735S 1) c4735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4735tl c4735tr (by decide +kernel) c4735tl_closed c4735tr_closed
noncomputable def c4735 : VerifiedNonhalting4 := ⟨c4735M,
  GhostNGram.check_neverHalts c4735M c4735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4735t_closed)⟩
noncomputable def c4736M : Machine 4 := unpackMachine4 3845071497
noncomputable def c4736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c70fc33f0c3000c303003f3cfc
noncomputable def c4736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fcf38fceff3bff2303b3f2c0c83f23fc83ce
noncomputable def c4736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4736tl c4736tr
noncomputable def c4736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4736t⟩
theorem c4736tl_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tl.values = true := by
  decide +kernel
theorem c4736tr_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736tr.values = true := by
  decide +kernel
theorem c4736t_closed : every (GhostNGram.checkLocal c4736M c4736S 1) c4736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4736tl c4736tr (by decide +kernel) c4736tl_closed c4736tr_closed
noncomputable def c4736 : VerifiedNonhalting4 := ⟨c4736M,
  GhostNGram.check_neverHalts c4736M c4736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4736t_closed)⟩
noncomputable def c4737M : Machine 4 := unpackMachine4 3851471497
noncomputable def c4737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c0ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4737t⟩
theorem c4737t_closed : every (GhostNGram.checkLocal c4737M c4737S 1) c4737t.values = true := by
  decide +kernel
noncomputable def c4737 : VerifiedNonhalting4 := ⟨c4737M,
  GhostNGram.check_neverHalts c4737M c4737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4737t_closed)⟩
noncomputable def c4738M : Machine 4 := unpackMachine4 3864271497
noncomputable def c4738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00f703d30f7cfc03c7c3000c0c3033f30f1
noncomputable def c4738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc0f3fcbff2303bc320fcb03233f7cfd30cb3f2
noncomputable def c4738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4738tl c4738tr
noncomputable def c4738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4738t⟩
theorem c4738tl_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738tl.values = true := by
  decide +kernel
theorem c4738tr_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738tr.values = true := by
  decide +kernel
theorem c4738t_closed : every (GhostNGram.checkLocal c4738M c4738S 1) c4738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4738tl c4738tr (by decide +kernel) c4738tl_closed c4738tr_closed
noncomputable def c4738 : VerifiedNonhalting4 := ⟨c4738M,
  GhostNGram.check_neverHalts c4738M c4738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4738t_closed)⟩
noncomputable def c4739M : Machine 4 := unpackMachine4 3867471497
noncomputable def c4739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c4739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef03c00ec038c0ecfc8ff230cbc320fcbff2
noncomputable def c4739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4739tl c4739tr
noncomputable def c4739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4739t⟩
theorem c4739tl_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tl.values = true := by
  decide +kernel
theorem c4739tr_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739tr.values = true := by
  decide +kernel
theorem c4739t_closed : every (GhostNGram.checkLocal c4739M c4739S 1) c4739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4739tl c4739tr (by decide +kernel) c4739tl_closed c4739tr_closed
noncomputable def c4739 : VerifiedNonhalting4 := ⟨c4739M,
  GhostNGram.check_neverHalts c4739M c4739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4739t_closed)⟩
noncomputable def c4740M : Machine 4 := unpackMachine4 3870671497
noncomputable def c4740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c4740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03fff20fcb3f23fc8c0e
noncomputable def c4740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4740tl c4740tr
noncomputable def c4740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4740t⟩
theorem c4740tl_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740tl.values = true := by
  decide +kernel
theorem c4740tr_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740tr.values = true := by
  decide +kernel
theorem c4740t_closed : every (GhostNGram.checkLocal c4740M c4740S 1) c4740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4740tl c4740tr (by decide +kernel) c4740tl_closed c4740tr_closed
noncomputable def c4740 : VerifiedNonhalting4 := ⟨c4740M,
  GhostNGram.check_neverHalts c4740M c4740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4740t_closed)⟩
noncomputable def c4741M : Machine 4 := unpackMachine4 3877071497
noncomputable def c4741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4cfc00c0c30f0c3cfc
noncomputable def c4741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c3ef0fb3f2f3f70320fc8ff2
noncomputable def c4741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4741tl c4741tr
noncomputable def c4741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4741t⟩
theorem c4741tl_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tl.values = true := by
  decide +kernel
theorem c4741tr_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741tr.values = true := by
  decide +kernel
theorem c4741t_closed : every (GhostNGram.checkLocal c4741M c4741S 1) c4741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4741tl c4741tr (by decide +kernel) c4741tl_closed c4741tr_closed
noncomputable def c4741 : VerifiedNonhalting4 := ⟨c4741M,
  GhostNGram.check_neverHalts c4741M c4741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4741t_closed)⟩
noncomputable def c4742M : Machine 4 := unpackMachine4 3880271497
noncomputable def c4742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc3c7c3d03f7cfcf0c7c3000c0c3033f00f1
noncomputable def c4742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03cc3ef0f8cfecfc8ff2c0cbc320fcbff2
noncomputable def c4742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4742tl c4742tr
noncomputable def c4742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4742t⟩
theorem c4742tl_closed : every (GhostNGram.checkLocal c4742M c4742S 1) c4742tl.values = true := by
  decide +kernel
theorem c4742tr_closed : every (GhostNGram.checkLocal c4742M c4742S 1) c4742tr.values = true := by
  decide +kernel
theorem c4742t_closed : every (GhostNGram.checkLocal c4742M c4742S 1) c4742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4742tl c4742tr (by decide +kernel) c4742tl_closed c4742tr_closed
noncomputable def c4742 : VerifiedNonhalting4 := ⟨c4742M,
  GhostNGram.check_neverHalts c4742M c4742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4742t_closed)⟩
noncomputable def c4743M : Machine 4 := unpackMachine4 3883471497
noncomputable def c4743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd33f3cfc00c0c30f0c00f1
noncomputable def c4743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c3ef0fb3f2c0cbc320fc8ff2
noncomputable def c4743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4743tl c4743tr
noncomputable def c4743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4743t⟩
theorem c4743tl_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743tl.values = true := by
  decide +kernel
theorem c4743tr_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743tr.values = true := by
  decide +kernel
theorem c4743t_closed : every (GhostNGram.checkLocal c4743M c4743S 1) c4743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4743tl c4743tr (by decide +kernel) c4743tl_closed c4743tr_closed
noncomputable def c4743 : VerifiedNonhalting4 := ⟨c4743M,
  GhostNGram.check_neverHalts c4743M c4743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4743t_closed)⟩
noncomputable def c4744M : Machine 4 := unpackMachine4 3893071497
noncomputable def c4744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c70fc00c0c3003f0cfc
noncomputable def c4744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e303cff2c0c83f2cfcbff2
noncomputable def c4744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4744tl c4744tr
noncomputable def c4744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4744t⟩
theorem c4744tl_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tl.values = true := by
  decide +kernel
theorem c4744tr_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744tr.values = true := by
  decide +kernel
theorem c4744t_closed : every (GhostNGram.checkLocal c4744M c4744S 1) c4744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4744tl c4744tr (by decide +kernel) c4744tl_closed c4744tr_closed
noncomputable def c4744 : VerifiedNonhalting4 := ⟨c4744M,
  GhostNGram.check_neverHalts c4744M c4744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4744t_closed)⟩
noncomputable def c4745M : Machine 4 := unpackMachine4 3896271497
noncomputable def c4745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c3ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4745t⟩
theorem c4745t_closed : every (GhostNGram.checkLocal c4745M c4745S 1) c4745t.values = true := by
  decide +kernel
noncomputable def c4745 : VerifiedNonhalting4 := ⟨c4745M,
  GhostNGram.check_neverHalts c4745M c4745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4745t_closed)⟩
noncomputable def c4746M : Machine 4 := unpackMachine4 3899471497
noncomputable def c4746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7cfc00c0c3033f00f1
noncomputable def c4746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c4746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4746tl c4746tr
noncomputable def c4746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4746t⟩
theorem c4746tl_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tl.values = true := by
  decide +kernel
theorem c4746tr_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746tr.values = true := by
  decide +kernel
theorem c4746t_closed : every (GhostNGram.checkLocal c4746M c4746S 1) c4746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4746tl c4746tr (by decide +kernel) c4746tl_closed c4746tr_closed
noncomputable def c4746 : VerifiedNonhalting4 := ⟨c4746M,
  GhostNGram.check_neverHalts c4746M c4746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4746t_closed)⟩
noncomputable def c4747M : Machine 4 := unpackMachine4 3841879497
noncomputable def c4747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c0fcfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4747t⟩
theorem c4747t_closed : every (GhostNGram.checkLocal c4747M c4747S 1) c4747t.values = true := by
  decide +kernel
noncomputable def c4747 : VerifiedNonhalting4 := ⟨c4747M,
  GhostNGram.check_neverHalts c4747M c4747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4747t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
