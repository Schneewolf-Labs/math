import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1332M : Machine 4 := unpackMachine4 4888647377
noncomputable def c1332tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fccccf30cfcc0ff30c3cc000c0c0cc3333033cc
noncomputable def c1332tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc43331cccc73c31cc0c40c310f0c40331
noncomputable def c1332tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1332tlll c1332tllr
noncomputable def c1332tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccb333233cc8c332003c4c032330c83332
noncomputable def c1332tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f233fc8ccf2003c8c0f2033c803f2
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1332tlrl c1332tlrr
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1332tll c1332tlr
noncomputable def c1332trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f380cce3333800ce30c380f0e33c38c0ce
noncomputable def c1332trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3ccf0f3cf3cf3f33cc0cf3c33ccccf30f3
noncomputable def c1332trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1332trll c1332trlr
noncomputable def c1332trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c3c0fcf03c300f3cfcf3ff33ffcf300f
noncomputable def c1332trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f30cf0fc3f3f0f0c33c3ccf
noncomputable def c1332trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c1332trrl c1332trrr
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1332t⟩
theorem c1332tlll_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tlll.values = true := by
  decide +kernel
theorem c1332tllr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tllr.values = true := by
  decide +kernel
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1332tlll c1332tllr (by decide +kernel) c1332tlll_closed c1332tllr_closed
theorem c1332tlrl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tlrl.values = true := by
  decide +kernel
theorem c1332tlrr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tlrr.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1332tlrl c1332tlrr (by decide +kernel) c1332tlrl_closed c1332tlrr_closed
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trll_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trll.values = true := by
  decide +kernel
theorem c1332trlr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trlr.values = true := by
  decide +kernel
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1332trll c1332trlr (by decide +kernel) c1332trll_closed c1332trlr_closed
theorem c1332trrl_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trrl.values = true := by
  decide +kernel
theorem c1332trrr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trrr.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c1332trrl c1332trrr (by decide +kernel) c1332trrl_closed c1332trrr_closed
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 4888647397
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc733310fcc403310f0c73c310ccc4303130f30cfcc033300030033c0c0cc333333031
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30e30038cc0e03fc803f230fc8cff2033c8cf32303c8cc3200fc4c03230cc8ccf2
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3cfccf30f3ccccc03330cccc3f33cc0ccc3ce33f380cce00338c0ce3333b3c33
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcf33f30cf0f33c33cfcfc3f330f0fc3f3c0fcffcf300f0cc3c30cf
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 4888647497
noncomputable def c1334tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331cc0c43c31cf0c4c3fc000c0c0fc333f03031
noncomputable def c1334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2303c80cf2333c8cc32cccc400f1300c8c332
noncomputable def c1334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1334tll c1334tlr
noncomputable def c1334trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333333333b3033cf0ccc0ce33038c30e003380cce
noncomputable def c1334trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0c33f30cf0f33c330fcf3cf300fcf03f330f
noncomputable def c1334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1334trl c1334trr
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1334t⟩
theorem c1334tll_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tll.values = true := by
  decide +kernel
theorem c1334tlr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tlr.values = true := by
  decide +kernel
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1334tll c1334tlr (by decide +kernel) c1334tll_closed c1334tlr_closed
theorem c1334trl_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trl.values = true := by
  decide +kernel
theorem c1334trr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334trr.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1334trl c1334trr (by decide +kernel) c1334trl_closed c1334trr_closed
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 4888647557
noncomputable def c1335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3103cc43f310ccc73c3100cc73331cc0c4cffc0c0c4ccfc000c0c0fc30ff03c31
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2333c8c0f2033c803f230cc8c032330c83ff10cfc733f1cffc4cf32
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1335tll c1335tlr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0cc0fce33f3b3c3333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c1335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf0f33c30cfcc33f3ccf0fc3c330fccc3f300fccfcf3ff3cf03f3f0f
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1335t⟩
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tll.values = true := by
  decide +kernel
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlr.values = true := by
  decide +kernel
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trl.values = true := by
  decide +kernel
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trr.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 4888647597
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc733310fcc403310f0c73c310ccc4303103ff0cffc333f0003003fc0c0fc30ff33031
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30e30038cc0e03fc803f230fc8cff2033c8cf32303c8cc3203fc4c03230cc8ccf2
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff30cfcf33f3cc3cf3333cfccf3cf3cc0ccc3ce33f380cce00338c0ce3333b3c33
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcf33f30cf0f33c33cfcfc3f330f0fc3f3c0fcffcf300f0cc3c30cf
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 4952695217
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f31cccc43f3100cc43c31cf0c433310c0c43f30cfcc03330000c00330cccc33031
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f2333c803f2303c8c33233cc80cf2300c8c3cd33f340ccd033c4c0cd33334cc32
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0ccc3ce33f3b3c330333800ce30338c30e30038cc0e33c38ccce
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf0f33c30cfcc33f3ccf0fc3c330fccc3f300fccfcf3ff3cf03f3f0f
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 4952775217
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c43f31cfcc43331cf0c40331cccc73031cffc0303103fc000300cfc333f00ffc03c31
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff200fc8c3f2033c8cf32303c8ccf2330c8cffd300c8c3fd303f4ccfd03ff4c332
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cf3f33cc3cf3c3333f3b3033cccccccce303380cce33c38c00e33038c30e00338c3ce
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcf33f30cf0f33c33cfcfc3f330f0fc3f3c0fcffcf300f0cc3c30cf
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 5016647217
noncomputable def c1339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c032cccc43f31cfcc73c3100cc73031000c030310f0c43331
noncomputable def c1339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c38cf0e33fc8c00e33038ccf200fc8c0f230cc8cf32033c8c3f2
noncomputable def c1339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1339tll c1339tlr
noncomputable def c1339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3cf33f3ccccf3f33cc3cccfcecc0ccccce303380cce30f3b3c33
noncomputable def c1339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330fcc03f3c0fccc3c30cf
noncomputable def c1339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1339trl c1339trr
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1339t⟩
theorem c1339tll_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tll.values = true := by
  decide +kernel
theorem c1339tlr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tlr.values = true := by
  decide +kernel
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1339tll c1339tlr (by decide +kernel) c1339tll_closed c1339tlr_closed
theorem c1339trl_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trl.values = true := by
  decide +kernel
theorem c1339trr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339trr.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1339trl c1339trr (by decide +kernel) c1339trl_closed c1339trr_closed
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 5080647217
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x64f20a5f2c993600009aa3b260a5f2ca6c80000a2601d80001438000015771ecb20000289800000653829e580052f073960014bc1000e002aec400000001800000000ca040002aee28164d80052f040005dc5382
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c801465f64f2005197e79c801465fce58002613d936000984f9e58002613cec9800a65f000e000d85e6c98000483cb26000120e79600009d2ce720a5f2c807601579bace580002748003aaee617
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2722072460466) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xab801455dc00280018000), (unpackWindows 10 3 5 0x339ccf3964f2764f3964f2c64d803b00038000), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2722072460466) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 3995847217
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233cb0f100c303103c7032
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333f00ecfc8ff2ffc8c03
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 4251847337
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00ef00c0f100c000c3030c32
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 4251847397
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc03c038003f00c03230c8c0c00c000c03c43f2
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 4251847537
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f130c8f323cf00fc00c03f030f00f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333fc03cc3b0cecf3bf03
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 4251847597
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe00c8c320fc8c3c00c033000f00f1
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc0c0c3033fc030c3b30e300cf03
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 4571863217
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0ccc0f3fcbff2c3c83f2cfcb00e
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 4571871217
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333fc320fcb00e3337ccd00c3c3003c4c32
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 4571879217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f33403230cb0f100c3c3003c4ccd
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333f00ecfc8ff2ffc8c33
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 4571911217
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf343fcd0f334fccd0cf3400f10c334fff03cfc3f3f0fffc0f0cd
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380f0e33038030e30c3803f2300380c32000c830320f0c80c0e
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf3330fcccff330f0ccfc330fc3830333c0cc3333
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 4571919217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f230cbc3203c8ccdf3340f100c3c30c3c7032
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcc3cf0ffc3fc33303f00e3fcbff230cc30f
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 4571943217
noncomputable def c1351tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f3303fcc0fc30000c0f030fc0c3fc30
noncomputable def c1351tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1fccc7ff31003c7f031ff3c3f3f0fffc3fc31
noncomputable def c1351tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1351tlll c1351tllr
noncomputable def c1351tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3dff0f4f33dfccf7f03dfcfc7fff13c0f4fc3d
noncomputable def c1351tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffdff3f4f3fdfcff43cfd0c3f4f0fdfc3f4fcfd
noncomputable def c1351tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c1351tlrl c1351tlrr
noncomputable def c1351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1351tll c1351tlr
noncomputable def c1351trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e30038300e3c03803f2000c830320f0c8000e
noncomputable def c1351trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e0cc38f30efcc3bfc0e330383c0e3f038c30e
noncomputable def c1351trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1351trll c1351trlr
noncomputable def c1351trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffceff338f3cefcf3bf0ce3fc3bff0e3c338fcce
noncomputable def c1351trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff330c33cfc330c0ccf0330f0ccf333
noncomputable def c1351trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c1351trrl c1351trrr
noncomputable def c1351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1351trl c1351trr
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1351t⟩
theorem c1351tlll_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tlll.values = true := by
  decide +kernel
theorem c1351tllr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tllr.values = true := by
  decide +kernel
theorem c1351tll_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1351tlll c1351tllr (by decide +kernel) c1351tlll_closed c1351tllr_closed
theorem c1351tlrl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tlrl.values = true := by
  decide +kernel
theorem c1351tlrr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tlrr.values = true := by
  decide +kernel
theorem c1351tlr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c1351tlrl c1351tlrr (by decide +kernel) c1351tlrl_closed c1351tlrr_closed
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1351tll c1351tlr (by decide +kernel) c1351tll_closed c1351tlr_closed
theorem c1351trll_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trll.values = true := by
  decide +kernel
theorem c1351trlr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trlr.values = true := by
  decide +kernel
theorem c1351trl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1351trll c1351trlr (by decide +kernel) c1351trll_closed c1351trlr_closed
theorem c1351trrl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trrl.values = true := by
  decide +kernel
theorem c1351trrr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trrr.values = true := by
  decide +kernel
theorem c1351trr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c1351trrl c1351trrr (by decide +kernel) c1351trrl_closed c1351trrr_closed
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1351trl c1351trr (by decide +kernel) c1351trl_closed c1351trr_closed
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 4571951217
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33f0ccc0e003b00ef03bc3200c8c3233f4030f0c00f1f3f43f2
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 4571959217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0f100c3c3003c4cfd
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333f00ecfc8ff2ffc8c33
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 4635847217
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f13fcc7ff31003c7fc313ccc7f031000c0f0313f0c7f331
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300380c0e030c83c3200fcbfff1000cbf3f1ff3c4f3f13ffc43032
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf38f3ce3c3383cce3f338cf0e0fc38330e00c38c30e03c3830ce
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf3330fcccff330f0ccfc333ff3830333c0cc3333
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 4891847337
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333f00ecc3bc3303c4c3200c030c33303f2
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 4891847397
noncomputable def c1356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x85085b4848d62142140d18358850850340124a142140d18358250850340004a142140d124928508503449248942140d000122508503401248942140d123580002501c0000000000c0000008508430060d6000094071235825085034
noncomputable def c1356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x4216dd49000010843140400004216c5014927d085541f0001f4215507c0127d085541f000000000c50149236141541f1248d2505507c01236141541f000070005507c0124a14216d21249285085b4801234941541f000074215507c
noncomputable def c1356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79541328712) c1356tlll c1356tllr
noncomputable def c1356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x49f42129f3a0001d084a7ce8001f42129f3a0073a1421283801ce00000a0e0073894212838000700029f3a0000216c51c080000003147020000210c51c0923580000070201249085b752524924216dd4960d6000001c08000085b74702
noncomputable def c1356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x48d6214213509835885084d4248d6094213508049242154d424924908553509835825084d424924a14153509249225054d420124a14153508001200054d4248d6000093509835800024d420124894153508001242154d42
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 321741403627322) c1356tlrl c1356tlrr
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 78418206025) c1356tll c1356tlr
noncomputable def c1356trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x123584214168649f3a142129b92358009416860073a142129b807ce25084a6e49f38942129b807ce85084a6e4923614167d89248d25059f620123614167d89249285b75f4a0004a16dd7d28049285b75f4a0123494167d8801ce25084a6e
noncomputable def c1356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x49f7e142154ac0012415412370077e142154ac07df2508552b49f7c942154ac07df8508552b0077c000054ac00008554121f358340000609c00074216ce170001c0003385c00074210ce17000000550487c01df2508552b
noncomputable def c1356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235325553117443) c1356trll c1356trlr
noncomputable def c1356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x48d0094216348d7c0250556d235f4214155b012361421615c048d25085857492349421615d248d85085857492340250615d24924214214b012340000615c00124214214b49249055048dc00004214214b012490850852d248d42141857
noncomputable def c1356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x358340250621cd60d421418870124a155049fc00008554127f0004a155049fd24928554127f0127d085b39dc00074216ce770007d085b39dd248d42142163358340250858c048d42142163358350850858d249f4216ce77
noncomputable def c1356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 321662995407203) c1356trrl c1356trrr
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5026207765047) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2243387210) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x2142125085085b4215614152505400154214002500002508430000c0000), (unpackWindows 13 3 6 0x1249f0127c001f60d61235849248049200048d60d49234048d0001c0000), c1356t⟩
theorem c1356tlll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlll.values = true := by
  decide +kernel
theorem c1356tllr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tllr.values = true := by
  decide +kernel
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79541328712) c1356tlll c1356tllr (by decide +kernel) c1356tlll_closed c1356tllr_closed
theorem c1356tlrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrl.values = true := by
  decide +kernel
theorem c1356tlrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrr.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 321741403627322) c1356tlrl c1356tlrr (by decide +kernel) c1356tlrl_closed c1356tlrr_closed
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 78418206025) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trll.values = true := by
  decide +kernel
theorem c1356trlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trlr.values = true := by
  decide +kernel
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235325553117443) c1356trll c1356trlr (by decide +kernel) c1356trll_closed c1356trlr_closed
theorem c1356trrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrl.values = true := by
  decide +kernel
theorem c1356trrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrr.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 321662995407203) c1356trrl c1356trrr (by decide +kernel) c1356trrl_closed c1356trrr_closed
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5026207765047) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2243387210) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 4891847537
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c43f130c83fc00c03f033f0ffc
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fc33c03b0cecf3bcf3
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 4891847597
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb00e30c83323cc8ffc03c4cfc00c03f00ff03f1
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3fcfff3333ccf3f3cf3cec3383cef0cc3f3
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 3935047217
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f1c3c03f000c303003c33f0
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c0cf03333f3cec03b0ce0f38c03
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 3999047217
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cb0f100c303103c7032
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc033fcbff2c03bc03
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 4255047237
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c0303c403000303f2
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 4255047257
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203c70f1c0cbc0c00c700c00c000c3033031
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff00cc0ff03fff2c03b3f2f3c83f23fc8c03
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 4255047277
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e300c03200c000c03c43f2
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 4255047297
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c003300c3f200c000c03c700e
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 4255047337
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c0303c403000303f2
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 4255047357
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3230cc800f10c0c43c31300c8cc0c30c30000c000c00c30300300031
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f0c33f30c300c0f33030c03c3003cc00ccc0e00fc8c00e0033b3c03
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 4255047377
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e300c03200c000c03c43f2
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 4255047397
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c003300c3f200c000c03c700e
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 4255047457
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cccfcc380ce300c0f10fc8c3100c003c3cc700e
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 4255047477
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cccf0fcb00e300c0f130c8c3c00c003cf0f3c32
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 4255047497
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c0303c403000f03f2
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 4255047537
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300f0cecf38f03c0383f10fc803c00c00f003c730e
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 4255047557
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c0303c403000f03f2
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 4255047577
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2300cbc032003cbc03c000c0003c300f000f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c03cf00ffc03c3003fc3c803f23003b3003
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 4255047597
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f30e300c0c303c43f200c033000f300e
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 4319095217
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c03003403003c43f2
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 4319175217
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300f0cecf38f03c03803d0fc80f100c00f00fc730e
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 4575063217
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33303cccfffcb00e0fcb3f23fc8c33
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 4575071217
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e30ccccd00c3c3003c43f2
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 4575079217
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbccd00cb0f100c3c3003c4ccd
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc333fcbff2c03bc33
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 4575119217
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb03203cb0f2c3c4ccd00c3c3003c7ccd
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f3c3ff0ff0ccc0fffcb00e30cc30f
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 4575143217
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3f7032c3cb0f1f0f7c3100c3c3003c4cfd
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f0c3f30ffc3cc33f0cccceffcb00ef338c0f
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 4575151217
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3f70320fcb0f100c3c3003c4cfd
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cc33ffcb00ef03bc33
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 4575159217
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfdc0cb0f100c3c3003c4cfd
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc333fcbff2c03bc33
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 4575183217
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f7ff000c3c30f3c00f1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333f3ce0fcb00ec338c33
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 4575191217
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cccf33333f3cec03b0ce0f38c33
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 4639047217
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f20fcb3f2c3c703200c3c3103c40f2
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f3c3ff0ff0ccc0f333bcce30cc30f
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 4895047237
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e30cc0f100c000c03303f2
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 4895047277
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0383f200380f100c00f003303f1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c033cc3b0cecf38c33
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 4895047297
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc038c33003c03200c00cc03c43f2
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 4895047337
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03b30e30cc0f100c033003303f2
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 4895047357
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f1cfcc400f1cccc403310ccc43f3130f300ccc3333000cc000c00cf030330cfcc
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce30c38cf0e300380ff233fc8cc0e00fc80cf2333c8cf32330c8c332303c8c3f2
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3cc3cf3cf30fccc3333ccccf3f33cf0cf30330f0cccfce33338c3ce0c0cc0333
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3c3ccfcf33f33cf0c33c3f0fcfc3c330fcc03f3c0fccc3f30cf
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 4895047377
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf33cf38c3333cf30e0fcb00e03c403003303cc0ccb0ce
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 4895047397
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf30cf0cecf38333c0383f10fc80cc00c00f003c730e
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 4895047477
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0e30cc00f00c83f200c00fc03c700e
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 4895047497
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f1c0c8cfc00c00fcc3f3cfc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cc333fcbff2c03bc33
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 4895047537
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cf0cecf38f33c0383f10fc80fc00c03f003c730e
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 4895047557
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc33c33b3ce3ccc3f2c0380f100c00fc0fc730e
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 4895047577
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc038c3303c403003f03f2
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 4895047597
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf30cf0cecf38f33c0383f10fc80fc00c03f003c730e
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 4959095217
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03b30e30cc0cd00c033003c43f2
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 4959175217
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cf0cecf38f33c0380fd0fc80f100c03f00fc730e
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 3877455237
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3370f1033400c00c0c3003c43f2
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 3877455337
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f3033c000cf0c033000c303030c3330
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10330cccf330f0cf03030ccc33f0c
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc83cdcf343f2c334ccd33c7cf10337ccd
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333c3feffcb03eccfb3fe
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 3877455437
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3370f1033403c00c0c3003c43f2
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 3877455457
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337c3103c70f130f3c3c00c0c3000f0c31
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccfc0f80fecfc8ff2ffcb0fe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 3877455537
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c03f0ff0ffc003cc3c03f000c0c3003c33f0
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1cff0ffc33f3cfc0ff3ffc
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbfcd0fcb3f20f373cdffc40cdc334fcd
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffec0fb0fe0ffbffe
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 3877455557
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3370f1033403c00c0c3003c43f2
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 4005463217
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203370cdc0c80f1c3c403100c0c30c0c400d
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 4069463217
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333fff20fcb3f23fcb03e
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 4133463217
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03303cccfc0f8003cfc8ff2ffcb003
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 4325463217
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb00d03370cd03c70f100c0c3000c400d
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03303cccf3fcbff2c3c83f2cfcb03e
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 4389463217
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03303cccfffc803e0fcb3f23fcb03e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 4453463217
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c80cdc33403203c70f100c0c3000c400d
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00fc03cc0fffcb03e0fcb3f23fc8c03
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 4581463217
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e30ccc0fcfc8ff203cb0f20fcbff2
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
