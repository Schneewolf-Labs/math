import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2641M : Machine 4 := unpackMachine4 23332313217
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 419353217
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c303f43fd00f8cf03fc033000c0c303cc00c1
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 483513237
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83c303f40c20f083cc0c0400c00c0c3003300c1
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 483513257
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c040cc00c0c3000303cc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e030c0c203f43fd00083c2
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 483513277
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc3043c1cf073013c04fcc33303cc0c040c1
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0803e030b0c20f0b0020c0b3fdc3f43fd000b302
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c30ccc30f0c3fecff80fe0cfb33ec3f80c3
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 483513597
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c3c203f40c200f83fc0c0403c00c0c3003f00c1
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 483673217
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303083c200f803d03f430100c0c3003043fd
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 483833237
noncomputable def c2648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2648tll c2648tlr
noncomputable def c2648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c203083fdcff70c203f433dccf73c133043c13f070fd
noncomputable def c2648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2648trl c2648trr
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2648t⟩
theorem c2648tll_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tll.values = true := by
  decide +kernel
theorem c2648tlr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tlr.values = true := by
  decide +kernel
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2648tll c2648tlr (by decide +kernel) c2648tll_closed c2648tlr_closed
theorem c2648trl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trl.values = true := by
  decide +kernel
theorem c2648trr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trr.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2648trl c2648trr (by decide +kernel) c2648trl_closed c2648trr_closed
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 483833257
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f08002c3f43fdcff4302
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 483833277
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0fd0ff73fd0cf733d3c040c1c3040fd
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ec3083c20c0b302030b3c2
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c3f83fecffb0c3
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 483833297
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd0fc0400c1c03040f01c3c04300c000c030300c004cf01
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0cc3c2000f803c2c0008c002c0f0800fe
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 483833457
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd3fc0400c1c03040f01c3c04303c000c030303c007cf01
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2c000bc00200f08003e
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 483833477
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f400020030700c1003f70f01f3c04303c000c0303003c04ff01
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f0008f00200f08003e
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 3043993217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fd0ff430100c0c3000040c1
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c30f0803e000c3c3
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 4323993217
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f08003e00f0c00c1000c0303003c0400fd
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 8163993217
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc03010304f3000c0c300cc0cf0
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c33e03083c200f83c3
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 15843993217
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c2000f803c300304303d000c0303003c0400fd
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 484313217
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c300f833e03080fd0ff43c20c04cf03fc033000c0c303cc00c1
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 485113237
noncomputable def c2659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2659tll c2659tlr
noncomputable def c2659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2659trl c2659trr
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2659t⟩
theorem c2659tll_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tll.values = true := by
  decide +kernel
theorem c2659tlr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tlr.values = true := by
  decide +kernel
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2659tll c2659tlr (by decide +kernel) c2659tll_closed c2659tlr_closed
theorem c2659trl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trl.values = true := by
  decide +kernel
theorem c2659trr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trr.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2659trl c2659trr (by decide +kernel) c2659trl_closed c2659trr_closed
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 485113257
noncomputable def c2660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c2660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2660tll c2660tlr
noncomputable def c2660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c2660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c2660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2660trl c2660trr
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2660t⟩
theorem c2660tll_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tll.values = true := by
  decide +kernel
theorem c2660tlr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tlr.values = true := by
  decide +kernel
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2660tll c2660tlr (by decide +kernel) c2660tll_closed c2660tlr_closed
theorem c2660trl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trl.values = true := by
  decide +kernel
theorem c2660trr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trr.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2660trl c2660trr (by decide +kernel) c2660trl_closed c2660trr_closed
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 485113277
noncomputable def c2661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f70c1cc04f01030433d
noncomputable def c2661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2661tll c2661tlr
noncomputable def c2661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecfc803ec0fb0f2c0cb33203c83f2
noncomputable def c2661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3c3fb3fe030ccc3
noncomputable def c2661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2661trl c2661trr
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2661t⟩
theorem c2661tll_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tll.values = true := by
  decide +kernel
theorem c2661tlr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tlr.values = true := by
  decide +kernel
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2661tll c2661tlr (by decide +kernel) c2661tll_closed c2661tlr_closed
theorem c2661trl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trl.values = true := by
  decide +kernel
theorem c2661trr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trr.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2661trl c2661trr (by decide +kernel) c2661trl_closed c2661trr_closed
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 3045273217
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40c100c0c300c0403d
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c03e3ff40f20fc80c3
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 5605273217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03c0400c1003f43001000c03030000073001
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c000f0033c0003300c803f2000f803c3
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 8165273217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf43010304c3d3cc0cf000c0c300cc0ff0
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33e0f0c0cf03c83f233f43fd3ff403e
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 9445273217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 15845273217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 18405273217
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc80fd33f4ffd0304c3d00c0c300c07c3d
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00c3c330fccff
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 23525273217
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 24805273217
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00f80f20fc83c333f4c3d03f430100c0c300304ffd
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 485433257
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f400c13fc07ff01c03040f01c3c04f00c000c03030f0007cf01
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c30c3fb30fe00f0f03f2f0fcbf0320c0c8f03200fc8003e
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 485433277
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f803c300fc8f032fc0c8003ef00c800c1003f4f00c000c0303003c073032
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 485433297
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40f0100304f001000c030303c033f001
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c30fef000c03f2cc0c8f032fc0c8003e
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 485433337
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803c3003f403f2000f8f00c03c04000c000c030300c03000c1
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 485433457
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f830fefc0cb30323c0c803f2003f40f0100304f03c000c03030fc007c032
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 485433477
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe00f0ff03200fc8003e03c0400c1000c030303c0f000fd
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 485433537
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff0fffc0cff0f3fc03ff030fc3c3f00ff0000c030303c0f003fc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff803c300ff833fe03ff80ff2000f800fd003040fc100fc830fe
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 485433577
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c03f2000f830fe03c0400c1000c030303c0f000fd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 3045593217
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1000cf257200034cd515000070d0003ca1004001728401b580001c370dc7ce9b8c37cf3a6e20340003000000000c00424000300c37007a5e000000c401
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1172e8f0e945c7bfc3a5cc07a65ddf78cf3ce9519877bfb5730ce997744453d2671f78007ce9517001e0690048fa5d14013fe974511196a99c7de07cf3a5
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 276207429) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x3a5ca1311100350fc00033ca134660d3b749cc077b7fe000697284c013a5d12a730ceede3801033d12a0040002439c80000d1e00469744a919a997daa
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x26f47ceee39bdcf3bb8c445effa9b9bdce9e25c446e8fa9b45ca65ab0e6b401de6345c0d3d20c4463e9c5f111007694c444769c5f111ffa717e6f47a7897
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 166228711503) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 75618821109) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 6 0x7bfffa8facf31f3ceece91e9a65ba31de1dae976970d30cf007003000), (unpackWindows 9 2 6 0x9bd7309ad46672045c111004000), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 276207429) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 166228711503) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 75618821109) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 4325593217
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x926c9b14002000379d2454000de75515000379d0000000c80400049a82010000000060004380001808a8e00006000000de8201
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x801be289515000038e0008d9362880023e4d8a2545437c9b14002000038e545526c9b140020df26c5245437c9b14915000038e
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624189712069) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8aa2d9364ac0003e4d413000001bd04c048b64d92b245401be329515006f8ca5454d9363289153e4d8ca5454f936328000364d413
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8800353f012237c94de2a88df25370122000d4fc048c9b25378aa2f9364ac048806f92b8aa201be4ae2a8c9b2537
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19526900011) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624169375946) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x37ca4d9006f7c9ad9340018000), (unpackWindows 6 3 5 0x22a88091545448a80020000), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624189712069) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19526900011) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624169375946) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 15845593217
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03f2000f803c300304f03d000c0303003c0400fd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 485913237
noncomputable def c2681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2681tll c2681tlr
noncomputable def c2681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2681trl c2681trr
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2681t⟩
theorem c2681tll_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tll.values = true := by
  decide +kernel
theorem c2681tlr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tlr.values = true := by
  decide +kernel
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2681tll c2681tlr (by decide +kernel) c2681tll_closed c2681tlr_closed
theorem c2681trl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trl.values = true := by
  decide +kernel
theorem c2681trr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trr.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2681trl c2681trr (by decide +kernel) c2681trl_closed c2681trr_closed
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 485913257
noncomputable def c2682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c2682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1c0f70c10f073c1cc04f013f330010c040c1
noncomputable def c2682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2682tll c2682tlr
noncomputable def c2682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc833203cb0f20ff73fdccf40fdc3f4032
noncomputable def c2682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3fe0cf80fec3f80c3
noncomputable def c2682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2682trl c2682trr
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2682t⟩
theorem c2682tll_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tll.values = true := by
  decide +kernel
theorem c2682tlr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tlr.values = true := by
  decide +kernel
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2682tll c2682tlr (by decide +kernel) c2682tll_closed c2682tlr_closed
theorem c2682trl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trl.values = true := by
  decide +kernel
theorem c2682trr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trr.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2682trl c2682trr (by decide +kernel) c2682trl_closed c2682trr_closed
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 485913277
noncomputable def c2683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c33c03f000c0c303cc33f0
noncomputable def c2683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fc10cf733dc3043c1cc04f0103073c1
noncomputable def c2683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2683tll c2683tlr
noncomputable def c2683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf83f2cfc803eccc80f20ff73fdc0cb0f2
noncomputable def c2683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2683trl c2683trr
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2683t⟩
theorem c2683tll_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tll.values = true := by
  decide +kernel
theorem c2683tlr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tlr.values = true := by
  decide +kernel
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2683tll c2683tlr (by decide +kernel) c2683tll_closed c2683tlr_closed
theorem c2683trl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683trl.values = true := by
  decide +kernel
theorem c2683trr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683trr.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2683trl c2683trr (by decide +kernel) c2683trl_closed c2683trr_closed
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 486073237
noncomputable def c2684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c2684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cf30fcccc070cc3330f0c0c3330c03303cc
noncomputable def c2684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2684tll c2684tlr
noncomputable def c2684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c83fdcff70f203f433dccf73c133043c13f070fd
noncomputable def c2684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2684trl c2684trr
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2684t⟩
theorem c2684tll_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tll.values = true := by
  decide +kernel
theorem c2684tlr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tlr.values = true := by
  decide +kernel
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2684tll c2684tlr (by decide +kernel) c2684tll_closed c2684tlr_closed
theorem c2684trl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684trl.values = true := by
  decide +kernel
theorem c2684trr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684trr.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2684trl c2684trr (by decide +kernel) c2684trl_closed c2684trr_closed
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 486073257
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4fc1c0f433dc3043c1cc04f0103073c1
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0f20fcb3f200c8332c3f43fdcff40f2
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 486073277
noncomputable def c2686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fd0f073c103070c13304fc1
noncomputable def c2686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c2686tll c2686tlr
noncomputable def c2686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03e03cb0f2cff7032ccc83f2
noncomputable def c2686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c2686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2686trl c2686trr
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2686t⟩
theorem c2686tll_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tll.values = true := by
  decide +kernel
theorem c2686tlr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tlr.values = true := by
  decide +kernel
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c2686tll c2686tlr (by decide +kernel) c2686tll_closed c2686tlr_closed
theorem c2686trl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trl.values = true := by
  decide +kernel
theorem c2686trr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trr.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2686trl c2686trr (by decide +kernel) c2686trl_closed c2686trr_closed
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 547513237
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0cfc0ff003c30f000c303030c0cf0
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304fcc03070c133303cc30300ccc3333cc
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8302cc08f02c3f43fdcf04fc103f73fd
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 547513257
noncomputable def c2688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc33f03fc30f000c0c3003c0cf0
noncomputable def c2688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f73c13f070c13f3300103043c1
noncomputable def c2688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2688tll c2688tlr
noncomputable def c2688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecc08f0200f8002c3f43fdcff4302
noncomputable def c2688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fe03fb0fe0ff8cc3
noncomputable def c2688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2688trl c2688trr
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2688t⟩
theorem c2688tll_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tll.values = true := by
  decide +kernel
theorem c2688tlr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tlr.values = true := by
  decide +kernel
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2688tll c2688tlr (by decide +kernel) c2688tll_closed c2688tlr_closed
theorem c2688trl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trl.values = true := by
  decide +kernel
theorem c2688trr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trr.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2688trl c2688trr (by decide +kernel) c2688trl_closed c2688trr_closed
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 547513277
noncomputable def c2689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c0c3003c0cf0
noncomputable def c2689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f070c13330fcc03043c1
noncomputable def c2689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2689tll c2689tlr
noncomputable def c2689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8f0200f83020ff73fdc00b302
noncomputable def c2689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c2689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2689trl c2689trr
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2689t⟩
theorem c2689tll_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tll.values = true := by
  decide +kernel
theorem c2689tlr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tlr.values = true := by
  decide +kernel
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2689tll c2689tlr (by decide +kernel) c2689tll_closed c2689tlr_closed
theorem c2689trl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689trl.values = true := by
  decide +kernel
theorem c2689trr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689trr.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2689trl c2689trr (by decide +kernel) c2689trl_closed c2689trr_closed
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 547673237
noncomputable def c2690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303000cc030cf000c303030c0ff0
noncomputable def c2690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3073ccc330ccc0f30fcc
noncomputable def c2690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2690tll c2690tlr
noncomputable def c2690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc083fdcf040fdc3f73fd
noncomputable def c2690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fec0f833eccf83fe
noncomputable def c2690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2690trl c2690trr
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2690t⟩
theorem c2690tll_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tll.values = true := by
  decide +kernel
theorem c2690tlr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tlr.values = true := by
  decide +kernel
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2690tll c2690tlr (by decide +kernel) c2690tll_closed c2690tlr_closed
theorem c2690trl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690trl.values = true := by
  decide +kernel
theorem c2690trr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690trr.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2690trl c2690trr (by decide +kernel) c2690trl_closed c2690trr_closed
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 547673257
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdcf0703dc30700103043c13f30c0c3330cf000c0c303fc0001
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ffb33e03f8cc300fb3023c080020ff73fd0c0833e
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 547673277
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff73c1c3043c103f40013330fcc3fc003030c0cf030300c1
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fe0cf803ec0fb302c0083023c0b33e
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 547673297
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fd00008c3c100f0703c1003f4c00100304300c000c030300000700c1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0c3f02000fb0f020c0080f0233c0800fe
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 547673457
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0400fdc030403c1c0f0700013c004303c000c030300000400c1
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c3003fb00fe00f0fcf023fc080f020000bc002c3c08003e
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 547673477
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd00f0703c1f0f07c00100304303c000c030300000700c1
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c3003fb00fe00f0fcf023fc080f02c0008f002c3c08003e
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 547833237
noncomputable def c2696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c2696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c13304fcc33303cccf300c1
noncomputable def c2696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2696tll c2696tlr
noncomputable def c2696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f0b3020ff73fd0c08f02
noncomputable def c2696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fec0f833eccf83fe
noncomputable def c2696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2696trl c2696trr
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2696t⟩
theorem c2696tll_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tll.values = true := by
  decide +kernel
theorem c2696tlr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tlr.values = true := by
  decide +kernel
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2696tll c2696tlr (by decide +kernel) c2696tll_closed c2696tlr_closed
theorem c2696trl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trl.values = true := by
  decide +kernel
theorem c2696trr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696trr.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2696trl c2696trr (by decide +kernel) c2696trl_closed c2696trr_closed
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 547833257
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x83fdcff40fdc30703dc3f70013330fcc3fc003030c0cf030300c1
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ffb33e03f8cc300f83c2cf080c2cc08f02c30833e
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 547833277
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08002c0083fd03f70fdcff40c13330fcc3fc003030c0cf030330c1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe03fb0fecff833e00fb03e0f08f02030b0c2cf0b33e
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 547833297
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0080f020000b00023000b00c1003f4300c000c030300030700fd
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c03f8c00300f0cc3c2000f803c233c083f02c0f0800fe
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 547833457
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00080f02c03f40002c000800c1c0304303c000c030303c00400fd
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f3c08ff0200f08003e
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 547833477
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0080f020000b0002f000b00c1003f4303c000c030300030700fd
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3f0f0c00fec03f803c3c0f0bc3c2f3c08ff0200f08003e
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 548313217
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c30ff430200f8ff00304f3000c0c3033c00fd
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 549273237
noncomputable def c2703tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4626400002831629600000a0c64a5800002830789900000a0c0043400000c01638d000003000000000000c00a58a000003008992800000c01938d00000300
noncomputable def c2703tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89928376159d0a58a0000d67489928000359d0a58a0dd856740006dd85d8541629b761761504627dd85d8520789f003761504627c00dd8541929b76176150
noncomputable def c2703tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132626276376904) c2703tlll c2703tllr
noncomputable def c2703tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31005929676174a841e265d85d2a11189976174a841e26400dd2a11189900374a848992a176159d1629600374a8464a5800dd2a11629676174a84
noncomputable def c2703tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c00dd8946264e0000dd3558a45d85d892592917617624946264000338a400040000dd3558a58000338a592960000ce291e264000338a4a58e0000dd35
noncomputable def c2703tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32046015009) c2703tlrl c2703tlrr
noncomputable def c2703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182014369617524) c2703tll c2703tlr
noncomputable def c2703trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x37541c0801e285d85d7d2918a176175f4000085d207028992a176175b401e20dd85d7d64a4400dd8944000085d85d6d2962a176175b4a4620dd85d7d
noncomputable def c2703trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x78a17527d9a264a85d4915a296283754456a264a0dd5115a2962a17546d1a264a85d51b46296380000343a264e00000d0e0000217546c78a58a85d4915a
noncomputable def c2703trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872526) c2703trll c2703trlr
noncomputable def c2703trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xdd504c01e285d859762918a176165d800007617480329188000365d801e20dd859760078837547d98a4620dd51f6600788000365d8a4620dd85976
noncomputable def c2703trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a45d85d522d18990037543b0001dd85d522d62917617548b58a5800dd50ed92960037543b64a59d85d48ac78997617522b46265d85d48ac78990037543b
noncomputable def c2703trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389873342566955) c2703trrl c2703trrr
noncomputable def c2703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 180743059054438) c2703trl c2703trr
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389849890120273) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x85d8437617617400dd0000c0000), (unpackWindows 15 3 6 0xa4620078918991e265929658a59929158a46264e2963a264a296280007000100000), c2703t⟩
theorem c2703tlll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlll.values = true := by
  decide +kernel
theorem c2703tllr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tllr.values = true := by
  decide +kernel
theorem c2703tll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132626276376904) c2703tlll c2703tllr (by decide +kernel) c2703tlll_closed c2703tllr_closed
theorem c2703tlrl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlrl.values = true := by
  decide +kernel
theorem c2703tlrr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlrr.values = true := by
  decide +kernel
theorem c2703tlr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32046015009) c2703tlrl c2703tlrr (by decide +kernel) c2703tlrl_closed c2703tlrr_closed
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182014369617524) c2703tll c2703tlr (by decide +kernel) c2703tll_closed c2703tlr_closed
theorem c2703trll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trll.values = true := by
  decide +kernel
theorem c2703trlr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trlr.values = true := by
  decide +kernel
theorem c2703trl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872526) c2703trll c2703trlr (by decide +kernel) c2703trll_closed c2703trlr_closed
theorem c2703trrl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trrl.values = true := by
  decide +kernel
theorem c2703trrr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trrr.values = true := by
  decide +kernel
theorem c2703trr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389873342566955) c2703trrl c2703trrr (by decide +kernel) c2703trrl_closed c2703trrr_closed
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 180743059054438) c2703trl c2703trr (by decide +kernel) c2703trl_closed c2703trr_closed
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389849890120273) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 549273257
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30032003f700fd3cf0433c1ccf07f3c1003043001cc007300c000c030303000700c1
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3c3c0f0cc3c3f03f8003e303f803c33fcc83f32cfcc8cf3203ccb0f32f3ccbff32
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 549273277
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f803c3300c80f32000f800c10cf07300c000c03030cc00400fd
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 549273297
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f400c10cf073001000c03030cc030f001
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc0fe3000c0f32f00c83032cc0c8003e
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 549273337
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe00f0c00fd03cc8003ecc03000c1000c030303003033c1
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 549273357
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0c0c3c03cf0cc0303330000c030300f0c03f30
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0400c10cf0733cccfc3330cccf3333fcc
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e00ff40f32000f800fd330f4c33d33cf40cfd
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c3cc300f0ccffe303f8ccfe30ff830c3
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 549273377
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f433c10ff073fcccc33333cc003073ff0ccfc03ff0cc3c000300c0c330300cfc3300c
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c33c303f0ccffe303f8c3fe00f0c0f3e300f8c33e03cc8c3fd03ff4cffd000f8cf3e
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 549273457
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f803c303cc8c032f00c8003e0cf04f00100307303c000c03030cc00400fd
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 549273477
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f8c0fe3c0c8c032f00c80f320cf07f00100307303c000c03030cc00400fd
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 549273537
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffccfff330fc30ff333fc0ffc3303c000c030300cfc0c0fc
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0cc0fe30ff8cffe03ff40f320cf043fc1003f4003e
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 549273557
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd303f433c1cfff000c10ff07303ccc3f033f0000c030300ffc333fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc333ff803c30cf0c0f3e303f80f3203ff4cffd000f8c3fe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 549273577
noncomputable def c2714t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c0f32000f8c0fe0030433c1000c03030cc0f000fd
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2714t⟩
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714t.values = true := by
  decide +kernel
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 549433257
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03203cc83032c03f700323c0c800c1c0307f00c000c03030f000400fd
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0fc3c33c3fbf0fe00f0f33f2fcfcbff32f3cc8ff320cfc8003e
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 549433277
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f803c30cfcbf03203cc8003ecc0c800fdf00cbf00c000c0303000304f032
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 549433297
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00300f0c003e03cc833f23c3f800fd3c0cbf00c000c0303000307f032
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 2) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 549433337
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe00f0c33f2003f40f32000f8f00cfc030000c000c030300c03000c1
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 549433457
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3000f8f0fe03cc8f032fc0c833f2f00c800c1003f7f03c000c03030fc0073032
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 549433477
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe00f0c0f320cfc8003e0030400fd000c03030fc0f3f032
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 549433537
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f00ff0000c03030fc0f003fc
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffe00f0cf3fe3c3f803fe03ff833f20ffc800fd003040fc103cc8003e
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 549433577
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c33f2000f8f0fe0030400fd000c03030fc0f00f32
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 549913237
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0fd0ff73fdcf04fc1c304cc10f040fd
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c3ccf80fe00fb03e0cfb0fe
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 549913257
noncomputable def c2724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc1cc040c13330fccc0070c1
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2724tll c2724tlr
noncomputable def c2724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803eccc8f3203cb3fd00cb0fdccf40fd0ff4332
noncomputable def c2724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2724t⟩
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tll.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tlr.values = true := by
  decide +kernel
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trl.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724trr.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 549913277
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f073c13f040c1c330ccc3f330c1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3ccb0f2cfc83320ff73fdc0cb332
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 550073217
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83c30ff433200f8ff00304f3000c0c3033c00fd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 739353237
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0fd00fb3f3c307ccc030700c00c0c3033300fd
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 739513257
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 739673257
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 739833257
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 739993257
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000803e00cfcf3
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 740313257
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f30700103070c1f030ccc00c303030c3ccc
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f300fb03e03f70fd0008cf3
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 740473257
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f400200fbcf3
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 740793257
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000803e00cfcf3
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 741113257
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f403200fbcf3
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 741273257
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c0103070c13333ccc00c0c30f033001
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf3c3f4032c0cbcf3
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 741433257
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf300c8c32f0cbcf3
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 741913257
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c30700103043c13330c0cf0300f000c0c30c3c3ccc
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc03e03fb0fdc0f40fd00cb0fe
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 742073257
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0040c1c304ccc00c0c30f033ccc
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f403200fbcf3
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
